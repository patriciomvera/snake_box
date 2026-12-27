import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4588025) (.fork (leaf 4522433) (leaf 4489617))) (.fork (leaf 101716973625397) (.fork (leaf 39729766433) (leaf 138003676356763)))) (.fork (.fork (leaf 16084282273381965851) (.fork (leaf 56007327) (leaf 136902151184565))) (.fork (.fork (leaf 44562194537) (leaf 68723570810925)) (.fork (leaf 442166977231) (leaf 57842559))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩,⟨(incC true 7 14 5 (by decide +kernel)),(monoC true 28 10 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 72022508068867) (.fork (leaf 130303738880045) (leaf 62129454243881))) (.fork (leaf 55597677) (.fork (leaf 16404059292234702979) (leaf 139104396091565)))) (.fork (.fork (leaf 140200551768223) (.fork (leaf 1188499817268455153417691201632) (leaf 54516201))) (.fork (.fork (leaf 931005867666333557036501762136) (leaf 138005018271867)) (.fork (leaf 130303738617901) (leaf 125908377247941))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 16 5 (by decide)),⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(monoC true 10 5 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 65427854876711) (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676))) (.fork (leaf 41206341687) (.fork (leaf 434381398715) (leaf 4292977)))) (.fork (.fork (leaf 112706183602189) (.fork (leaf 105014166282395) (leaf 21441080778755))) (.fork (.fork (leaf 141304358904001) (leaf 87421576536091)) (.fork (leaf 59930162339885) (leaf 1010224360840220446634527490072))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56318661) (.fork (leaf 689) (leaf 113811198713999))) (.fork (.fork (leaf 62127843434513) (leaf 124806583574659)) (.fork (leaf 475457037097) (leaf 4588029)))) (.fork (.fork (leaf 66528037642281) (.fork (leaf 54225993848) (leaf 55794309))) (.fork (.fork (leaf 4407735) (leaf 43219853397)) (.fork (leaf 1183547452574598831010953281630) (leaf 440421933773))))) :=
  ⟨⟨⟨(monoC true 20 5 (by decide)),⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(monoC true 17 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 41 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(incC true 6 13 3 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4489677) (.fork (leaf 472101184289) (leaf 38118957065))) (.fork (leaf 99509627953189) (.fork (leaf 4473219) (leaf 4538825)))) (.fork (.fork (leaf 120409073868827) (.fork (leaf 56728311) (leaf 46732801187861))) (.fork (.fork (leaf 4399639) (leaf 125909316427875)) (.fork (leaf 54860307) (leaf 95119231787051))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),⟨(incC true 27 55 8 (by decide +kernel)),(carry (bothC h 3 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 123709085524113) (.fork (leaf 1247920940039696207939779362936) (leaf 58384713))) (.fork (.fork (leaf 139105066770555) (leaf 124807926014083)) (.fork (leaf 452503003883) (leaf 99516876496949)))) (.fork (.fork (leaf 601) (.fork (leaf 52828443) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 467537224469) (leaf 85218258280467)) (.fork (leaf 460020114175) (leaf 673))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 35 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 1 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(incC true 19 38 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54139323) (.fork (leaf 44535523155985) (leaf 140204444672183))) (.fork (leaf 89618989211651) (.fork (leaf 4506029) (leaf 4424189)))) (.fork (.fork (leaf 4538837) (.fork (leaf 1005271996146404660473263865878) (leaf 455724622579))) (.fork (.fork (leaf 25840603766799) (leaf 42817151055)) (.fork (leaf 123710025097375) (leaf 53598585))))) :=
  ⟨⟨⟨(monoC true 8 4 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 17, 65, 81] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(incC true 16 32 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bothC h 38 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(monoC true 5 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (.fork (leaf 4506097) (leaf 106113677910161))) (.fork (.fork (leaf 470893077275) (leaf 67626072629275)) (.fork (leaf 136903762026649) (leaf 107213323526147)))) (.fork (.fork (leaf 102815008776219) (.fork (leaf 141304358510783) (leaf 4563499))) (.fork (.fork (leaf 54696447) (leaf 4260137)) (.fork (leaf 132505178579145) (leaf 58384681))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(endC h 19 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 72020360486915) (.fork (leaf 97318390046765) (leaf 4489723))) (.fork (leaf 4374829) (.fork (leaf 119311307448517) (leaf 51809779796)))) (.fork (.fork (leaf 55450203) (.fork (leaf 42334217805837) (leaf 42145980485))) (.fork (.fork (leaf 435992208065) (leaf 114912723574861)) (.fork (leaf 122606218076303) (leaf 57285435))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 17, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (missingC h 41 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 15 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bothC h 33 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(monoC true 25 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407727) (.fork (leaf 141304224686273) (leaf 62125695672337))) (.fork (leaf 119310502109321) (.fork (leaf 4456857) (leaf 56367819)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 124801751244899) (leaf 141302345441441))) (.fork (.fork (leaf 54352341) (leaf 4587983)) (.fork (leaf 62127843418129) (leaf 476933612333))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(monoC true 20 8 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(incC true 30 61 11 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 15976165094388424707) (.fork (leaf 106115288719541) (leaf 43756789853))) (.fork (leaf 4407775) (.fork (leaf 139104664330421) (leaf 123708011454609)))) (.fork (.fork (leaf 99513654485029) (.fork (leaf 4571523) (leaf 4538779))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 48453926946)) (.fork (leaf 55530505183301) (leaf 129207851573347))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bothC h 45 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (missingC h 16 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (.fork (leaf 450892194535) (leaf 4374827))) (.fork (.fork (leaf 4424185) (leaf 58384741)) (.fork (leaf 139105067229307) (leaf 4571585)))) (.fork (.fork (leaf 49796268086) (.fork (leaf 4538769) (leaf 55220799))) (.fork (.fork (leaf 134702591025205) (leaf 40132468775)) (.fork (leaf 138003407790235) (leaf 112706183635021))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),⟨(incC true 13 26 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(endC h 49 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(monoC true 14 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bothC h 18 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 15940131898786537499) (.fork (leaf 44964896879) (leaf 131406606491791))) (.fork (leaf 4440533) (.fork (leaf 66527500754985) (leaf 55614063)))) (.fork (.fork (leaf 42682916941) (.fork (leaf 31339772813353) (leaf 53565813))) (.fork (.fork (leaf 4424177) (leaf 88521357598865)) (.fork (leaf 57465681) (leaf 22541129293831))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel)),⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(monoC true 16 6 (by decide))⟩⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(monoC true 5 2 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132503030849709) (.fork (leaf 123709622493337) (leaf 703197093815532109814848192524))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819)) (.fork (leaf 130307497500845) (leaf 56548065)))) (.fork (.fork (leaf 4489697) (.fork (leaf 54663675) (leaf 732911281978543932467369525284))) (.fork (.fork (leaf 4276601) (leaf 130303739125805)) (.fork (leaf 1252872095844639916863203786938) (leaf 4243837))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(monoC true 21 8 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 51407077454) (.fork (leaf 47834058006599) (leaf 4473317))) (.fork (leaf 453979579121) (.fork (leaf 42334217707533) (leaf 623)))) (.fork (.fork (leaf 53205321) (.fork (leaf 105014032031895) (leaf 1064685864255900868649226977326))) (.fork (.fork (leaf 141304224751841) (leaf 62125695672361)) (.fork (leaf 4473321) (leaf 1010214688548219814063071363096))))) :=
  ⟨⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 15 31 5 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 3 2 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 461496689413) (.fork (leaf 106115691372719) (leaf 42686259806))) (.fork (.fork (leaf 44535388905489) (leaf 58203051)) (.fork (leaf 457201197817) (leaf 55528894341157)))) (.fork (.fork (leaf 4587981) (.fork (leaf 136905641205941) (leaf 106113677861009))) (.fork (.fork (leaf 57662313) (leaf 68725718556701)) (.fork (leaf 575) (leaf 4530727))))) :=
  ⟨⟨⟨(incC true 20 41 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(monoC true 30 10 (by decide))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140203907735727) (.fork (leaf 4440475) (leaf 464852542219))) (.fork (leaf 48051224604) (.fork (leaf 127008828317795) (leaf 990414902064898750246514917392)))) (.fork (.fork (leaf 137997233119323) (.fork (leaf 1247920940039705221736103870584) (leaf 140204578660475))) (.fork (.fork (leaf 95115071037453) (leaf 50601672770)) (.fork (leaf 1079557465668652625655670014100) (leaf 4972718))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(incC true 22 44 9 (by decide +kernel))⟩⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (missingC h 32 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (dblC h 22 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53008689) (.fork (leaf 911196409186092210184164016208) (leaf 57105189))) (.fork (leaf 141304358969569) (.fork (leaf 68727060930605) (leaf 15940171481205268579)))) (.fork (.fork (leaf 56187573) (.fork (leaf 138001260109979) (leaf 45636067449))) (.fork (.fork (leaf 443643552467) (leaf 1143928535577249675705230868558)) (.fork (leaf 124805644050563) (leaf 58022805))))) :=
  ⟨⟨⟨(monoC true 2 1 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(monoC true 24 9 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 19 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(carry (bothC h 59 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 10 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53823291506) (.fork (leaf 641) (leaf 123709890896077))) (.fork (leaf 69827109511271) (.fork (leaf 4588017) (leaf 57613155)))) (.fork (.fork (leaf 132503030833297) (.fork (leaf 136904298930329) (leaf 4432411))) (.fork (.fork (leaf 4456905) (leaf 16228415060087103611)) (.fork (leaf 464449839883) (leaf 129207986053219))))) :=
  ⟨⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(monoC true 27 7 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 448207512287) (.fork (leaf 123709085556881) (leaf 137997098901619))) (.fork (.fork (leaf 72020360519683) (leaf 4588027)) (.fork (leaf 70927023825015) (leaf 4424133)))) (.fork (.fork (leaf 52212482138) (.fork (leaf 118208171548823) (leaf 95117218521101))) (.fork (.fork (leaf 110511187435657) (leaf 437334549187)) (.fork (leaf 68727597867061) (leaf 1228113899115946189564484649072))))) :=
  ⟨⟨⟨(incC true 11 22 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 17, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(incC true 4 8 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506031) (.fork (leaf 141303956250817) (leaf 123709622509721))) (.fork (leaf 69826572574823) (.fork (leaf 16516663028424859803) (leaf 105015642808479)))) (.fork (.fork (leaf 124801482776611) (.fork (leaf 1188499817268455153417153937504) (leaf 931005867408065628105368862776))) (.fork (.fork (leaf 62127843385361) (leaf 58399683)) (.fork (leaf 96218744217647) (leaf 140204578824383))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(monoC true 31 11 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 85214097530891) (.fork (leaf 136901614297269) (leaf 655))) (.fork (.fork (leaf 112711552868493) (leaf 53959077)) (.fork (leaf 56628540153895) (leaf 473577759523)))) (.fork (.fork (leaf 583) (.fork (leaf 101716972740661) (leaf 56908557))) (.fork (.fork (leaf 4424129) (leaf 133605897822307)) (.fork (leaf 55073325) (leaf 935920755438411884356153589818))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(monoC true 7 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel)),(incC true 28 56 8 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(monoC true 23 8 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4497955) (.fork (leaf 58384761) (leaf 140204713140347))) (.fork (leaf 4243835) (.fork (leaf 4555201) (leaf 4506001)))) (.fork (.fork (leaf 57729259741193) (.fork (leaf 101716973494325) (leaf 593))) (.fork (.fork (leaf 138003407855771) (leaf 4432411)) (.fork (leaf 16079778123998781467) (leaf 136905372803273))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 665) (.fork (leaf 141302345244833) (leaf 473846227747))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 52883652708)) (.fork (leaf 455456154355) (leaf 437603017411)))) (.fork (.fork (leaf 121509793341517) (.fork (leaf 68727329169461) (leaf 57449295))) (.fork (.fork (leaf 106114751783085) (leaf 123709622493385)) (.fork (leaf 1129071441495703231432567619656) (leaf 69826572574767))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(incC true 28 56 10 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(incC true 4 8 4 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(monoC true 26 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132507057627309) (.fork (leaf 56531679) (leaf 4424161))) (.fork (leaf 54532587) (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068)))) (.fork (.fork (leaf 55401045) (.fork (leaf 615) (leaf 39033266823171))) (.fork (.fork (leaf 141304358772929) (leaf 68726792233005)) (.fork (leaf 16516627844052246619) (leaf 1010224360840251973481320841240))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),⟨(monoC true 21 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 10 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 15 4 (by decide)),⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139100905971885) (.fork (leaf 124801482793059) (leaf 5014110))) (.fork (.fork (leaf 54303183) (leaf 4407759)) (.fork (leaf 99517413531813) (leaf 58186665)))) (.fork (.fork (leaf 62129453998121) (.fork (leaf 54494462076) (leaf 457066963705))) (.fork (.fork (leaf 645) (leaf 53778831)) (.fork (leaf 29140078370853) (leaf 4506061))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(monoC true 30 9 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(incC true 17 35 6 (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(monoC true 6 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 66528440279095) (.fork (leaf 57645927) (leaf 68725718556749))) (.fork (leaf 569) (.fork (leaf 4497955) (leaf 4587977)))) (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 464718308107) (leaf 54876693))) (.fork (.fork (leaf 4210987) (leaf 132505178546321)) (.fork (leaf 137997233119347) (leaf 1247920940039705215139034103928))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),⟨(incC true 22 44 8 (by decide +kernel)),(monoC true 12 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204578857083) (.fork (leaf 124808194449539) (leaf 55253571))) (.fork (.fork (leaf 134702322458677) (leaf 40669405231)) (.fork (leaf 139103322218701) (leaf 911196408632676376074215096368)))) (.fork (.fork (leaf 57088803) (.fork (leaf 105015105675311) (leaf 123710025179351))) (.fork (.fork (leaf 67627146567723) (leaf 16408510665058967587)) (.fork (leaf 56171187) (leaf 138001394393243))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(monoC true 14 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel)),(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 24 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 45501833335) (.fork (leaf 443509318355) (leaf 1143928535060736335292688089166))) (.fork (leaf 136905775440087) (.fork (leaf 58006419) (leaf 107211175518211)))) (.fork (.fork (leaf 4555181) (.fork (leaf 4440573) (leaf 4587989))) (.fork (.fork (leaf 62129454227497) (leaf 1084509830362490931464203714614)) (.fork (leaf 639) (leaf 140202833862815))))) :=
  ⟨⟨⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),⟨(incC true 8 16 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel)),⟨(monoC true 29 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (.fork (leaf 4530727) (leaf 123705863954577))) (.fork (.fork (leaf 40134925950983) (leaf 106114751766673)) (.fork (leaf 136904298930377) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 136904835801289) (.fork (leaf 16480616639220310139) (leaf 120407194820635))) (.fork (.fork (leaf 46843117578) (leaf 4588001)) (.fork (leaf 448073278175) (leaf 4276521))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 114912724066449) (.fork (leaf 4407719) (leaf 72022507970563))) (.fork (leaf 130304007577645) (.fork (leaf 4522491) (leaf 51944013910)))) (.fork (.fork (leaf 454248047345) (.fork (leaf 629) (leaf 122608365592731))) (.fork (.fork (leaf 141304224555201) (leaf 16228362279233740827)) (.fork (leaf 138004616012003) (leaf 4473241))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 15 31 7 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 461765157637) (.fork (leaf 140200686117039) (leaf 124802288115811))) (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 931005867666333555936184696888)) (.fork (leaf 58383297) (leaf 66526426882133)))) (.fork (.fork (leaf 85214231765019) (.fork (leaf 15971660945005240323) (leaf 136905372803301))) (.fork (.fork (leaf 55958169) (leaf 653)) (.fork (leaf 53942691) (leaf 56628003282983))))) :=
  ⟨⟨⟨(incC true 20 41 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 18 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 7 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 134705544077493) (.fork (leaf 4596271) (leaf 4571547))) (.fork (leaf 56892171) (.fork (leaf 1109271653573455062324326301760) (leaf 129207851311203)))) (.fork (.fork (leaf 990414901474535384244131266576) (.fork (leaf 55056939) (leaf 137996964552795))) (.fork (.fork (leaf 4456953) (leaf 58384743)) (.fork (leaf 1054795642494563965795006758954) (leaf 139105067163771))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 23 7 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel)),⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),(endC h 50 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 95115071070253) (.fork (leaf 4596271) (leaf 61029942616163))) (.fork (leaf 4555235) (.fork (leaf 4571537) (leaf 452368769771)))) (.fork (.fork (leaf 599) (.fork (leaf 123709890928845) (leaf 911196409186092209084383756336))) (.fork (.fork (leaf 85218258313243) (leaf 15935627749403353115)) (.fork (leaf 56138415) (leaf 136901614280857))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel)),(incC true 14 28 4 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel))⟩,⟨(monoC true 19 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 671) (.fork (leaf 54122937) (leaf 140204444672231))) (.fork (leaf 473980461859) (.fork (leaf 4440493) (leaf 4473301)))) (.fork (.fork (leaf 455590388467) (.fork (leaf 5218380) (leaf 53582199))) (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 4456945)) (.fork (leaf 106113677910169) (leaf 470758843163))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 8 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 28 56 11 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 16 32 6 (by decide +kernel)),⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 40133315338247) (.fork (leaf 67626341195803) (leaf 1129071441495734758279361364040))) (.fork (.fork (leaf 16476099295160590435) (leaf 139104127393965)) (.fork (leaf 125909315919971) (leaf 46440415236)))) (.fork (.fork (leaf 4522465) (.fork (leaf 4571535) (leaf 54680061))) (.fork (.fork (leaf 4301323) (leaf 58384669)) (.fork (leaf 72018749874179) (leaf 4407803))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel)),(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4268551) (.fork (leaf 56630151028807) (leaf 4506085))) (.fork (leaf 55433817) (.fork (leaf 435857973953) (leaf 4391281)))) (.fork (.fork (leaf 122606218076311) (.fork (leaf 57269049) (leaf 1064700371882249584611865968782))) (.fork (.fork (leaf 141304224751809) (leaf 812149115899509319876720771140)) (.fork (leaf 4506089) (leaf 56351433))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 15 6 (by decide)),⟨(incC true 3 7 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel)),⟨(monoC true 25 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 106115691372703) (.fork (leaf 5218911) (leaf 113811198828687))) (.fork (.fork (leaf 54335955) (leaf 4506063)) (.fork (leaf 476799378221) (leaf 141304358985919)))) (.fork (.fork (leaf 70927023808625) (.fork (leaf 136904835915977) (leaf 55827081))) (.fork (.fork (leaf 43488321625) (leaf 440690401997)) (.fork (leaf 136905641074869) (leaf 123705863905425))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 30 61 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩⟩,⟨⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 472369652513) (.fork (leaf 40134926016521) (leaf 68725718491165))) (.fork (leaf 38655893521) (.fork (leaf 99513654550581) (leaf 4538755)))) (.fork (.fork (leaf 132507191861423) (.fork (leaf 4489627) (leaf 1109271653573446052925511303232))) (.fork (.fork (leaf 48185458718) (leaf 990414902064898750246649135120)) (.fork (leaf 55024167) (leaf 4571563))))) :=
  ⟨⟨⟨(incC true 27 55 10 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 7 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 14 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204578398331) (.fork (leaf 742796666782183246296282071052) (leaf 125907840344261))) (.fork (.fork (leaf 117110136316053) (leaf 452771472107)) (.fork (leaf 4424117) (leaf 88521357615255)))) (.fork (.fork (leaf 467805692693) (.fork (leaf 8246941245443) (leaf 141304358969537))) (.fork (.fork (leaf 26941189365777) (leaf 62129722466349)) (.fork (leaf 15935667331822084195) (leaf 1208304440598833875863278518376))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 24 49 9 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1010224360840251973481186525208) (.fork (leaf 138001260044443) (leaf 681))) (.fork (leaf 96217938927759) (.fork (leaf 124805778268291) (leaf 475322802985)))) (.fork (.fork (leaf 4522493) (.fork (leaf 4235779) (leaf 57731139051561))) (.fork (.fork (leaf 55777923) (leaf 66524279119913)) (.fork (leaf 54428711542787) (leaf 4424141))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 17 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 69827109511255) (.fork (leaf 138005152948451) (leaf 99513654485043))) (.fork (leaf 136903761928345) (.fork (leaf 4440451) (leaf 4473289)))) (.fork (.fork (leaf 16223910910703919227) (.fork (leaf 56711925) (leaf 47245819920))) (.fork (.fork (leaf 133606032564323) (leaf 132505178579089)) (.fork (leaf 137997098901611) (leaf 58384695))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel)),⟨(monoC true 22 7 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 72022508003331) (.fork (leaf 1158778375661147563935220793428) (leaf 70927023825007))) (.fork (leaf 4440517) (.fork (leaf 66528037642343) (leaf 42414448713)))) (.fork (.fork (leaf 66528306044981) (.fork (leaf 141303956119745) (leaf 16512158879041675419))) (.fork (.fork (leaf 138004481728683) (leaf 4571545)) (.fork (leaf 56498907) (leaf 140200551833775))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124802288148579) (.fork (leaf 133) (leaf 1188499817268455153417690808416))) (.fork (.fork (leaf 54483429) (leaf 114912858316945)) (.fork (leaf 478410187567) (leaf 140204578693311)))) (.fork (.fork (leaf 135804653068439) (.fork (leaf 70926889590897) (leaf 136904835899593))) (.fork (.fork (leaf 55990941) (leaf 106115288703145)) (.fork (leaf 44025258081) (leaf 442032743119))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel)),⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 10 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(incC true 31 62 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 18 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 47 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56627600613383) (.fork (leaf 57826173) (leaf 134702322573365))) (.fork (leaf 134702322065461) (.fork (leaf 4456897) (leaf 4243813)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4424081) (leaf 451160662759))) (.fork (.fork (leaf 139105066262651) (leaf 4522489)) (.fork (leaf 58384765) (leaf 64328208916533))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)) (by decide +kernel)),⟨(monoC true 28 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,⟨(endC h 61 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 470624609051) (leaf 97318524526737))) (.fork (.fork (leaf 136904298930389) (leaf 1129071441200555326253214793800)) (.fork (leaf 62129856700463) (leaf 463107498759)))) (.fork (.fork (leaf 4456929) (.fork (leaf 4505999) (leaf 1044890913106860332580175134758))) (.fork (.fork (leaf 58384657) (leaf 138004481400955)) (.fork (leaf 4243757) (leaf 1119166712108022117865006071876))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel)),⟨(incC true 26 52 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 7 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 886434585716887172541300916262) (.fork (leaf 4440549) (leaf 55417431))) (.fork (leaf 24740957921293) (.fork (leaf 41743278143) (leaf 53188935)))) (.fork (.fork (leaf 87421577519247) (.fork (leaf 57252663) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 141304224751857) (leaf 26941055115281)) (.fork (leaf 120406925860891) (leaf 16512123694669062235))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel)),⟨(carry (bothC h 30 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel)),⟨(monoC true 25 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 56335047) (leaf 124801751228515))) (.fork (.fork (leaf 5014111) (leaf 54319569)) (.fork (leaf 62127843418185) (leaf 125906229502117)))) (.fork (.fork (leaf 476665144109) (.fork (leaf 141304358985967) (leaf 66527500509225))) (.fork (.fork (leaf 54628696190) (leaf 4456855)) (.fork (leaf 55810695) (leaf 4473271))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel)),⟨(monoC true 20 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 30 61 9 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 440556167885) (.fork (leaf 4538829) (leaf 139104933028021))) (.fork (leaf 472235418401) (.fork (leaf 51132995575837) (leaf 38521659407)))) (.fork (.fork (leaf 99513654517813) (.fork (leaf 4505987) (leaf 140203907735759))) (.fork (.fork (leaf 4407707) (leaf 54893079)) (.fork (leaf 132506252353681) (leaf 137997233119339))))) :=
  ⟨⟨⟨(incC true 6 13 4 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 27 55 9 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 58384719) (leaf 140204578791547))) (.fork (leaf 124808731320451) (.fork (leaf 50467438656) (leaf 128108474425541)))) (.fork (.fork (leaf 452637237995) (.fork (leaf 134702322327605) (leaf 4972590))) (.fork (.fork (leaf 911196409186092210184164016176) (leaf 112706183602245)) (.fork (leaf 467671458581) (leaf 131404458745903))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel)),⟨(endC h 38 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel)),⟨(carry (missingC h 31 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 14 28 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,⟨(incC true 24 49 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141304358969585) (.fork (leaf 26941189365801) (leaf 62129722662957))) (.fork (leaf 16404006515675783203) (.fork (leaf 1208304440340565946931072008296) (leaf 460154348287)))) (.fork (.fork (leaf 138001528610971) (.fork (leaf 679) (leaf 54155709))) (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 62127843434569)) (.fork (leaf 136905775440055) (leaf 4571565))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4465183) (.fork (leaf 66527500738633) (leaf 53689057392))) (.fork (.fork (leaf 455858856691) (leaf 43433863553039)) (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169)))) (.fork (.fork (leaf 1138976170883411369896697168012) (.fork (leaf 4555249) (leaf 123708011454623))) (.fork (.fork (leaf 132504104607917) (leaf 123709622395033)) (.fork (leaf 4407683) (leaf 4424137))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16476112489837125755) (.fork (leaf 56695539) (leaf 54712833))) (.fork (leaf 132506252353741) (.fork (leaf 137997233135739) (leaf 72019286777859)))) (.fork (.fork (leaf 4555259) (.fork (leaf 1158785629216065251710269030484) (leaf 100615985504407))) (.fork (.fork (leaf 92919001391241) (leaf 141303956250849)) (.fork (leaf 16223858129850556443) (leaf 140200686117023))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel)),⟨(monoC true 22 6 (by decide)),(monoC true 11 6 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124801482776643) (.fork (leaf 1188499817268455151218130681952) (leaf 123709085573325))) (.fork (.fork (leaf 931005867666333557035696324664) (leaf 478275953455)) (.fork (leaf 131403384971407) (leaf 85214097530899)))) (.fork (.fork (leaf 132506789388489) (.fork (leaf 55974555) (leaf 101717107974297))) (.fork (.fork (leaf 43891023967) (leaf 57809787)) (.fork (leaf 39058595863) (leaf 70926084202577))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel)),⟨(monoC true 18 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 46 (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,⟨(carry (bothC h 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 64, 40] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 881482221023039860632889884708) (leaf 133605898084451))) (.fork (leaf 451026428647) (.fork (leaf 4473337) (leaf 58384753)))) (.fork (.fork (leaf 4407723) (.fork (leaf 139105067032699) (leaf 124807791796355))) (.fork (.fork (leaf 50064736314) (leaf 4588003)) (.fork (leaf 55237185) (leaf 40266702889))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 13 26 5 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 5 (by decide)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139103322218709) (.fork (leaf 52642485) (leaf 911196409186092210183895384112))) (.fork (.fork (leaf 57072417) (leaf 131403384938543)) (.fork (leaf 4522495) (leaf 56154801)))) (.fork (.fork (leaf 45099130993) (.fork (leaf 62127843434573) (leaf 57990033))) (.fork (.fork (leaf 4489645) (leaf 1257824460501553204927940493436)) (.fork (leaf 4522453) (leaf 66528037642341))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel)),⟨(incC true 0 1 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩,⟨⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53286355050) (.fork (leaf 55630449) (leaf 66524279136309))) (.fork (leaf 140202833862863) (.fork (leaf 1138976170440675999679115264076) (leaf 4489713)))) (.fork (.fork (leaf 123705863954585) (.fork (leaf 4243741) (leaf 127008827564131))) (.fork (.fork (leaf 4538849) (leaf 447939044063)) (.fork (leaf 4227369) (leaf 123709085556937))))) :=
  ⟨⟨⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),⟨(monoC true 16 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 72019286745091) (.fork (leaf 4440571) (leaf 4555237))) (.fork (.fork (leaf 454113813233) (leaf 767577834835439091427274276902)) (.fork (leaf 130306155323469) (leaf 141304224686305)))) (.fork (.fork (leaf 4424089) (.fork (leaf 461630923525) (leaf 673482905652448238364382052364))) (.fork (.fork (leaf 985462537371051437238592258062) (leaf 58219437)) (.fork (leaf 105015105904783) (leaf 140204578889967))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel)),⟨(incC true 20 41 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 457335431929) (.fork (leaf 4571575) (leaf 649))) (.fork (leaf 30239724216359) (.fork (leaf 827006209981051255601953849414) (leaf 139104664461493)))) (.fork (.fork (leaf 123708011454617) (.fork (leaf 577) (leaf 4563499))) (.fork (.fork (leaf 4522395) (leaf 56875785)) (.fork (leaf 1109271653573455062323789299776) (leaf 46734412161093))))) :=
  ⟨⟨⟨(incC true 17 35 8 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 133606435217507) (.fork (leaf 990414902064898750246649167888) (leaf 55040553))) (.fork (.fork (leaf 137996964618331) (leaf 1247920940039705221737177874552)) (.fork (leaf 72018481422339) (leaf 138005018534011)))) (.fork (.fork (leaf 97318389293101) (.fork (leaf 4260209) (leaf 88521357615247))) (.fork (.fork (leaf 141304358904033) (leaf 62125695688749)) (.fork (leaf 1010224360840251973481320742936) (leaf 106115557138605))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 46173003905) (.fork (leaf 113810124972175) (leaf 443777786579))) (.fork (leaf 124806046703747) (.fork (leaf 58039191) (leaf 4268551)))) (.fork (.fork (leaf 4555261) (.fork (leaf 66528037642313) (leaf 53762445))) (.fork (.fork (leaf 4440525) (leaf 138005287166179)) (.fork (leaf 57629541) (leaf 99509896421429))))) :=
  ⟨⟨⟨(carry (bothC h 63 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel)),⟨(monoC true 29 11 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506057) (.fork (leaf 464584073995) (leaf 47380054034))) (.fork (.fork (leaf 125909316690019) (leaf 54843921)) (.fork (leaf 737863646672391243276268879882) (leaf 137997098901595)))) (.fork (.fork (leaf 72020360585219) (.fork (leaf 1158785629363652716749034913876) (leaf 62129454243913))) (.fork (.fork (leaf 633) (leaf 437468783299)) (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),⟨(incC true 22 44 7 (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 17, 65] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57432909) (.fork (leaf 4571567) (leaf 141303419248833))) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 62129856897071) (leaf 16408563441617887363)))) (.fork (.fork (leaf 56515293) (.fork (leaf 140200551833759) (leaf 1188490447982663666200514658400))) (.fork (.fork (leaf 4407695) (leaf 54499815)) (.fork (leaf 931005867666333557036501762104) (leaf 7129))))) :=
  ⟨⟨⟨(monoC true 26 7 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 21 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel)),(limitC h true)⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1262776220732490710621275799678) (.fork (leaf 85218258296859) (leaf 106115288703129))) (.fork (.fork (leaf 657) (leaf 33538661785629)) (.fork (leaf 53975463) (leaf 473711993635)))) (.fork (.fork (leaf 138003542139035) (.fork (leaf 56924943) (leaf 4489665))) (.fork (.fork (leaf 49259331630) (leaf 4456849)) (.fork (leaf 140204577906811) (leaf 4555257))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 5 (by decide)),(incC true 28 56 9 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel)),⟨(monoC true 23 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 22 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (.fork (leaf 4522433) (leaf 4489617))) (.fork (leaf 101716973625397) (.fork (leaf 39729766433) (leaf 138003676356763)))) (.fork (.fork (leaf 16084282273381965851) (.fork (leaf 56007327) (leaf 136902151184565))) (.fork (.fork (leaf 44562194537) (leaf 68723570810925)) (.fork (leaf 442166977231) (leaf 57842559))))) (.fork (.fork (.fork (leaf 72022508068867) (.fork (leaf 130303738880045) (leaf 62129454243881))) (.fork (leaf 55597677) (.fork (leaf 16404059292234702979) (leaf 139104396091565)))) (.fork (.fork (leaf 140200551768223) (.fork (leaf 1188499817268455153417691201632) (leaf 54516201))) (.fork (.fork (leaf 931005867666333557036501762136) (leaf 138005018271867)) (.fork (leaf 130303738617901) (leaf 125908377247941)))))) (.fork (.fork (.fork (.fork (leaf 65427854876711) (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676))) (.fork (leaf 41206341687) (.fork (leaf 434381398715) (leaf 4292977)))) (.fork (.fork (leaf 112706183602189) (.fork (leaf 105014166282395) (leaf 21441080778755))) (.fork (.fork (leaf 141304358904001) (leaf 87421576536091)) (.fork (leaf 59930162339885) (leaf 1010224360840220446634527490072))))) (.fork (.fork (.fork (leaf 56318661) (.fork (leaf 689) (leaf 113811198713999))) (.fork (.fork (leaf 62127843434513) (leaf 124806583574659)) (.fork (leaf 475457037097) (leaf 4588029)))) (.fork (.fork (leaf 66528037642281) (.fork (leaf 54225993848) (leaf 55794309))) (.fork (.fork (leaf 4407735) (leaf 43219853397)) (.fork (leaf 1183547452574598831010953281630) (leaf 440421933773))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489677) (.fork (leaf 472101184289) (leaf 38118957065))) (.fork (leaf 99509627953189) (.fork (leaf 4473219) (leaf 4538825)))) (.fork (.fork (leaf 120409073868827) (.fork (leaf 56728311) (leaf 46732801187861))) (.fork (.fork (leaf 4399639) (leaf 125909316427875)) (.fork (leaf 54860307) (leaf 95119231787051))))) (.fork (.fork (.fork (leaf 123709085524113) (.fork (leaf 1247920940039696207939779362936) (leaf 58384713))) (.fork (.fork (leaf 139105066770555) (leaf 124807926014083)) (.fork (leaf 452503003883) (leaf 99516876496949)))) (.fork (.fork (leaf 601) (.fork (leaf 52828443) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 467537224469) (leaf 85218258280467)) (.fork (leaf 460020114175) (leaf 673)))))) (.fork (.fork (.fork (.fork (leaf 54139323) (.fork (leaf 44535523155985) (leaf 140204444672183))) (.fork (leaf 89618989211651) (.fork (leaf 4506029) (leaf 4424189)))) (.fork (.fork (leaf 4538837) (.fork (leaf 1005271996146404660473263865878) (leaf 455724622579))) (.fork (.fork (leaf 25840603766799) (leaf 42817151055)) (.fork (leaf 123710025097375) (leaf 53598585))))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (.fork (leaf 4506097) (leaf 106113677910161))) (.fork (.fork (leaf 470893077275) (leaf 67626072629275)) (.fork (leaf 136903762026649) (leaf 107213323526147)))) (.fork (.fork (leaf 102815008776219) (.fork (leaf 141304358510783) (leaf 4563499))) (.fork (.fork (leaf 54696447) (leaf 4260137)) (.fork (leaf 132505178579145) (leaf 58384681)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72020360486915) (.fork (leaf 97318390046765) (leaf 4489723))) (.fork (leaf 4374829) (.fork (leaf 119311307448517) (leaf 51809779796)))) (.fork (.fork (leaf 55450203) (.fork (leaf 42334217805837) (leaf 42145980485))) (.fork (.fork (leaf 435992208065) (leaf 114912723574861)) (.fork (leaf 122606218076303) (leaf 57285435))))) (.fork (.fork (.fork (leaf 4407727) (.fork (leaf 141304224686273) (leaf 62125695672337))) (.fork (leaf 119310502109321) (.fork (leaf 4456857) (leaf 56367819)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 124801751244899) (leaf 141302345441441))) (.fork (.fork (leaf 54352341) (leaf 4587983)) (.fork (leaf 62127843418129) (leaf 476933612333)))))) (.fork (.fork (.fork (.fork (leaf 15976165094388424707) (.fork (leaf 106115288719541) (leaf 43756789853))) (.fork (leaf 4407775) (.fork (leaf 139104664330421) (leaf 123708011454609)))) (.fork (.fork (leaf 99513654485029) (.fork (leaf 4571523) (leaf 4538779))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 48453926946)) (.fork (leaf 55530505183301) (leaf 129207851573347))))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (.fork (leaf 450892194535) (leaf 4374827))) (.fork (.fork (leaf 4424185) (leaf 58384741)) (.fork (leaf 139105067229307) (leaf 4571585)))) (.fork (.fork (leaf 49796268086) (.fork (leaf 4538769) (leaf 55220799))) (.fork (.fork (leaf 134702591025205) (leaf 40132468775)) (.fork (leaf 138003407790235) (leaf 112706183635021))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15940131898786537499) (.fork (leaf 44964896879) (leaf 131406606491791))) (.fork (leaf 4440533) (.fork (leaf 66527500754985) (leaf 55614063)))) (.fork (.fork (leaf 42682916941) (.fork (leaf 31339772813353) (leaf 53565813))) (.fork (.fork (leaf 4424177) (leaf 88521357598865)) (.fork (leaf 57465681) (leaf 22541129293831))))) (.fork (.fork (.fork (leaf 132503030849709) (.fork (leaf 123709622493337) (leaf 703197093815532109814848192524))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819)) (.fork (leaf 130307497500845) (leaf 56548065)))) (.fork (.fork (leaf 4489697) (.fork (leaf 54663675) (leaf 732911281978543932467369525284))) (.fork (.fork (leaf 4276601) (leaf 130303739125805)) (.fork (leaf 1252872095844639916863203786938) (leaf 4243837)))))) (.fork (.fork (.fork (.fork (leaf 51407077454) (.fork (leaf 47834058006599) (leaf 4473317))) (.fork (leaf 453979579121) (.fork (leaf 42334217707533) (leaf 623)))) (.fork (.fork (leaf 53205321) (.fork (leaf 105014032031895) (leaf 1064685864255900868649226977326))) (.fork (.fork (leaf 141304224751841) (leaf 62125695672361)) (.fork (leaf 4473321) (leaf 1010214688548219814063071363096))))) (.fork (.fork (.fork (leaf 461496689413) (.fork (leaf 106115691372719) (leaf 42686259806))) (.fork (.fork (leaf 44535388905489) (leaf 58203051)) (.fork (leaf 457201197817) (leaf 55528894341157)))) (.fork (.fork (leaf 4587981) (.fork (leaf 136905641205941) (leaf 106113677861009))) (.fork (.fork (leaf 57662313) (leaf 68725718556701)) (.fork (leaf 575) (leaf 4530727))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140203907735727) (.fork (leaf 4440475) (leaf 464852542219))) (.fork (leaf 48051224604) (.fork (leaf 127008828317795) (leaf 990414902064898750246514917392)))) (.fork (.fork (leaf 137997233119323) (.fork (leaf 1247920940039705221736103870584) (leaf 140204578660475))) (.fork (.fork (leaf 95115071037453) (leaf 50601672770)) (.fork (leaf 1079557465668652625655670014100) (leaf 4972718))))) (.fork (.fork (.fork (leaf 53008689) (.fork (leaf 911196409186092210184164016208) (leaf 57105189))) (.fork (leaf 141304358969569) (.fork (leaf 68727060930605) (leaf 15940171481205268579)))) (.fork (.fork (leaf 56187573) (.fork (leaf 138001260109979) (leaf 45636067449))) (.fork (.fork (leaf 443643552467) (leaf 1143928535577249675705230868558)) (.fork (leaf 124805644050563) (leaf 58022805)))))) (.fork (.fork (.fork (.fork (leaf 53823291506) (.fork (leaf 641) (leaf 123709890896077))) (.fork (leaf 69827109511271) (.fork (leaf 4588017) (leaf 57613155)))) (.fork (.fork (leaf 132503030833297) (.fork (leaf 136904298930329) (leaf 4432411))) (.fork (.fork (leaf 4456905) (leaf 16228415060087103611)) (.fork (leaf 464449839883) (leaf 129207986053219))))) (.fork (.fork (.fork (leaf 448207512287) (.fork (leaf 123709085556881) (leaf 137997098901619))) (.fork (.fork (leaf 72020360519683) (leaf 4588027)) (.fork (leaf 70927023825015) (leaf 4424133)))) (.fork (.fork (leaf 52212482138) (.fork (leaf 118208171548823) (leaf 95117218521101))) (.fork (.fork (leaf 110511187435657) (leaf 437334549187)) (.fork (leaf 68727597867061) (leaf 1228113899115946189564484649072))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506031) (.fork (leaf 141303956250817) (leaf 123709622509721))) (.fork (leaf 69826572574823) (.fork (leaf 16516663028424859803) (leaf 105015642808479)))) (.fork (.fork (leaf 124801482776611) (.fork (leaf 1188499817268455153417153937504) (leaf 931005867408065628105368862776))) (.fork (.fork (leaf 62127843385361) (leaf 58399683)) (.fork (leaf 96218744217647) (leaf 140204578824383))))) (.fork (.fork (.fork (leaf 85214097530891) (.fork (leaf 136901614297269) (leaf 655))) (.fork (.fork (leaf 112711552868493) (leaf 53959077)) (.fork (leaf 56628540153895) (leaf 473577759523)))) (.fork (.fork (leaf 583) (.fork (leaf 101716972740661) (leaf 56908557))) (.fork (.fork (leaf 4424129) (leaf 133605897822307)) (.fork (leaf 55073325) (leaf 935920755438411884356153589818)))))) (.fork (.fork (.fork (.fork (leaf 4497955) (.fork (leaf 58384761) (leaf 140204713140347))) (.fork (leaf 4243835) (.fork (leaf 4555201) (leaf 4506001)))) (.fork (.fork (leaf 57729259741193) (.fork (leaf 101716973494325) (leaf 593))) (.fork (.fork (leaf 138003407855771) (leaf 4432411)) (.fork (leaf 16079778123998781467) (leaf 136905372803273))))) (.fork (.fork (.fork (leaf 665) (.fork (leaf 141302345244833) (leaf 473846227747))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 52883652708)) (.fork (leaf 455456154355) (leaf 437603017411)))) (.fork (.fork (leaf 121509793341517) (.fork (leaf 68727329169461) (leaf 57449295))) (.fork (.fork (leaf 106114751783085) (leaf 123709622493385)) (.fork (leaf 1129071441495703231432567619656) (leaf 69826572574767)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132507057627309) (.fork (leaf 56531679) (leaf 4424161))) (.fork (leaf 54532587) (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068)))) (.fork (.fork (leaf 55401045) (.fork (leaf 615) (leaf 39033266823171))) (.fork (.fork (leaf 141304358772929) (leaf 68726792233005)) (.fork (leaf 16516627844052246619) (leaf 1010224360840251973481320841240))))) (.fork (.fork (.fork (leaf 139100905971885) (.fork (leaf 124801482793059) (leaf 5014110))) (.fork (.fork (leaf 54303183) (leaf 4407759)) (.fork (leaf 99517413531813) (leaf 58186665)))) (.fork (.fork (leaf 62129453998121) (.fork (leaf 54494462076) (leaf 457066963705))) (.fork (.fork (leaf 645) (leaf 53778831)) (.fork (leaf 29140078370853) (leaf 4506061)))))) (.fork (.fork (.fork (.fork (leaf 66528440279095) (.fork (leaf 57645927) (leaf 68725718556749))) (.fork (leaf 569) (.fork (leaf 4497955) (leaf 4587977)))) (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 464718308107) (leaf 54876693))) (.fork (.fork (leaf 4210987) (leaf 132505178546321)) (.fork (leaf 137997233119347) (leaf 1247920940039705215139034103928))))) (.fork (.fork (.fork (leaf 140204578857083) (.fork (leaf 124808194449539) (leaf 55253571))) (.fork (.fork (leaf 134702322458677) (leaf 40669405231)) (.fork (leaf 139103322218701) (leaf 911196408632676376074215096368)))) (.fork (.fork (leaf 57088803) (.fork (leaf 105015105675311) (leaf 123710025179351))) (.fork (.fork (leaf 67627146567723) (leaf 16408510665058967587)) (.fork (leaf 56171187) (leaf 138001394393243))))))) (.fork (.fork (.fork (.fork (.fork (leaf 45501833335) (.fork (leaf 443509318355) (leaf 1143928535060736335292688089166))) (.fork (leaf 136905775440087) (.fork (leaf 58006419) (leaf 107211175518211)))) (.fork (.fork (leaf 4555181) (.fork (leaf 4440573) (leaf 4587989))) (.fork (.fork (leaf 62129454227497) (leaf 1084509830362490931464203714614)) (.fork (leaf 639) (leaf 140202833862815))))) (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (.fork (leaf 4530727) (leaf 123705863954577))) (.fork (.fork (leaf 40134925950983) (leaf 106114751766673)) (.fork (leaf 136904298930377) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 136904835801289) (.fork (leaf 16480616639220310139) (leaf 120407194820635))) (.fork (.fork (leaf 46843117578) (leaf 4588001)) (.fork (leaf 448073278175) (leaf 4276521)))))) (.fork (.fork (.fork (.fork (leaf 114912724066449) (.fork (leaf 4407719) (leaf 72022507970563))) (.fork (leaf 130304007577645) (.fork (leaf 4522491) (leaf 51944013910)))) (.fork (.fork (leaf 454248047345) (.fork (leaf 629) (leaf 122608365592731))) (.fork (.fork (leaf 141304224555201) (leaf 16228362279233740827)) (.fork (leaf 138004616012003) (leaf 4473241))))) (.fork (.fork (.fork (leaf 461765157637) (.fork (leaf 140200686117039) (leaf 124802288115811))) (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 931005867666333555936184696888)) (.fork (leaf 58383297) (leaf 66526426882133)))) (.fork (.fork (leaf 85214231765019) (.fork (leaf 15971660945005240323) (leaf 136905372803301))) (.fork (.fork (leaf 55958169) (leaf 653)) (.fork (leaf 53942691) (leaf 56628003282983)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134705544077493) (.fork (leaf 4596271) (leaf 4571547))) (.fork (leaf 56892171) (.fork (leaf 1109271653573455062324326301760) (leaf 129207851311203)))) (.fork (.fork (leaf 990414901474535384244131266576) (.fork (leaf 55056939) (leaf 137996964552795))) (.fork (.fork (leaf 4456953) (leaf 58384743)) (.fork (leaf 1054795642494563965795006758954) (leaf 139105067163771))))) (.fork (.fork (.fork (leaf 95115071070253) (.fork (leaf 4596271) (leaf 61029942616163))) (.fork (leaf 4555235) (.fork (leaf 4571537) (leaf 452368769771)))) (.fork (.fork (leaf 599) (.fork (leaf 123709890928845) (leaf 911196409186092209084383756336))) (.fork (.fork (leaf 85218258313243) (leaf 15935627749403353115)) (.fork (leaf 56138415) (leaf 136901614280857)))))) (.fork (.fork (.fork (.fork (leaf 671) (.fork (leaf 54122937) (leaf 140204444672231))) (.fork (leaf 473980461859) (.fork (leaf 4440493) (leaf 4473301)))) (.fork (.fork (leaf 455590388467) (.fork (leaf 5218380) (leaf 53582199))) (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 4456945)) (.fork (leaf 106113677910169) (leaf 470758843163))))) (.fork (.fork (.fork (leaf 40133315338247) (.fork (leaf 67626341195803) (leaf 1129071441495734758279361364040))) (.fork (.fork (leaf 16476099295160590435) (leaf 139104127393965)) (.fork (leaf 125909315919971) (leaf 46440415236)))) (.fork (.fork (leaf 4522465) (.fork (leaf 4571535) (leaf 54680061))) (.fork (.fork (leaf 4301323) (leaf 58384669)) (.fork (leaf 72018749874179) (leaf 4407803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4268551) (.fork (leaf 56630151028807) (leaf 4506085))) (.fork (leaf 55433817) (.fork (leaf 435857973953) (leaf 4391281)))) (.fork (.fork (leaf 122606218076311) (.fork (leaf 57269049) (leaf 1064700371882249584611865968782))) (.fork (.fork (leaf 141304224751809) (leaf 812149115899509319876720771140)) (.fork (leaf 4506089) (leaf 56351433))))) (.fork (.fork (.fork (leaf 106115691372703) (.fork (leaf 5218911) (leaf 113811198828687))) (.fork (.fork (leaf 54335955) (leaf 4506063)) (.fork (leaf 476799378221) (leaf 141304358985919)))) (.fork (.fork (leaf 70927023808625) (.fork (leaf 136904835915977) (leaf 55827081))) (.fork (.fork (leaf 43488321625) (leaf 440690401997)) (.fork (leaf 136905641074869) (leaf 123705863905425)))))) (.fork (.fork (.fork (.fork (leaf 472369652513) (.fork (leaf 40134926016521) (leaf 68725718491165))) (.fork (leaf 38655893521) (.fork (leaf 99513654550581) (leaf 4538755)))) (.fork (.fork (leaf 132507191861423) (.fork (leaf 4489627) (leaf 1109271653573446052925511303232))) (.fork (.fork (leaf 48185458718) (leaf 990414902064898750246649135120)) (.fork (leaf 55024167) (leaf 4571563))))) (.fork (.fork (.fork (leaf 140204578398331) (.fork (leaf 742796666782183246296282071052) (leaf 125907840344261))) (.fork (.fork (leaf 117110136316053) (leaf 452771472107)) (.fork (leaf 4424117) (leaf 88521357615255)))) (.fork (.fork (leaf 467805692693) (.fork (leaf 8246941245443) (leaf 141304358969537))) (.fork (.fork (leaf 26941189365777) (leaf 62129722466349)) (.fork (leaf 15935667331822084195) (leaf 1208304440598833875863278518376)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1010224360840251973481186525208) (.fork (leaf 138001260044443) (leaf 681))) (.fork (leaf 96217938927759) (.fork (leaf 124805778268291) (leaf 475322802985)))) (.fork (.fork (leaf 4522493) (.fork (leaf 4235779) (leaf 57731139051561))) (.fork (.fork (leaf 55777923) (leaf 66524279119913)) (.fork (leaf 54428711542787) (leaf 4424141))))) (.fork (.fork (.fork (leaf 69827109511255) (.fork (leaf 138005152948451) (leaf 99513654485043))) (.fork (leaf 136903761928345) (.fork (leaf 4440451) (leaf 4473289)))) (.fork (.fork (leaf 16223910910703919227) (.fork (leaf 56711925) (leaf 47245819920))) (.fork (.fork (leaf 133606032564323) (leaf 132505178579089)) (.fork (leaf 137997098901611) (leaf 58384695)))))) (.fork (.fork (.fork (.fork (leaf 72022508003331) (.fork (leaf 1158778375661147563935220793428) (leaf 70927023825007))) (.fork (leaf 4440517) (.fork (leaf 66528037642343) (leaf 42414448713)))) (.fork (.fork (leaf 66528306044981) (.fork (leaf 141303956119745) (leaf 16512158879041675419))) (.fork (.fork (leaf 138004481728683) (leaf 4571545)) (.fork (leaf 56498907) (leaf 140200551833775))))) (.fork (.fork (.fork (leaf 124802288148579) (.fork (leaf 133) (leaf 1188499817268455153417690808416))) (.fork (.fork (leaf 54483429) (leaf 114912858316945)) (.fork (leaf 478410187567) (leaf 140204578693311)))) (.fork (.fork (leaf 135804653068439) (.fork (leaf 70926889590897) (leaf 136904835899593))) (.fork (.fork (leaf 55990941) (leaf 106115288703145)) (.fork (leaf 44025258081) (leaf 442032743119))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56627600613383) (.fork (leaf 57826173) (leaf 134702322573365))) (.fork (leaf 134702322065461) (.fork (leaf 4456897) (leaf 4243813)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4424081) (leaf 451160662759))) (.fork (.fork (leaf 139105066262651) (leaf 4522489)) (.fork (leaf 58384765) (leaf 64328208916533))))) (.fork (.fork (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 470624609051) (leaf 97318524526737))) (.fork (.fork (leaf 136904298930389) (leaf 1129071441200555326253214793800)) (.fork (leaf 62129856700463) (leaf 463107498759)))) (.fork (.fork (leaf 4456929) (.fork (leaf 4505999) (leaf 1044890913106860332580175134758))) (.fork (.fork (leaf 58384657) (leaf 138004481400955)) (.fork (leaf 4243757) (leaf 1119166712108022117865006071876)))))) (.fork (.fork (.fork (.fork (leaf 886434585716887172541300916262) (.fork (leaf 4440549) (leaf 55417431))) (.fork (leaf 24740957921293) (.fork (leaf 41743278143) (leaf 53188935)))) (.fork (.fork (leaf 87421577519247) (.fork (leaf 57252663) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 141304224751857) (leaf 26941055115281)) (.fork (leaf 120406925860891) (leaf 16512123694669062235))))) (.fork (.fork (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 56335047) (leaf 124801751228515))) (.fork (.fork (leaf 5014111) (leaf 54319569)) (.fork (leaf 62127843418185) (leaf 125906229502117)))) (.fork (.fork (leaf 476665144109) (.fork (leaf 141304358985967) (leaf 66527500509225))) (.fork (.fork (leaf 54628696190) (leaf 4456855)) (.fork (leaf 55810695) (leaf 4473271))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 440556167885) (.fork (leaf 4538829) (leaf 139104933028021))) (.fork (leaf 472235418401) (.fork (leaf 51132995575837) (leaf 38521659407)))) (.fork (.fork (leaf 99513654517813) (.fork (leaf 4505987) (leaf 140203907735759))) (.fork (.fork (leaf 4407707) (leaf 54893079)) (.fork (leaf 132506252353681) (leaf 137997233119339))))) (.fork (.fork (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 58384719) (leaf 140204578791547))) (.fork (leaf 124808731320451) (.fork (leaf 50467438656) (leaf 128108474425541)))) (.fork (.fork (leaf 452637237995) (.fork (leaf 134702322327605) (leaf 4972590))) (.fork (.fork (leaf 911196409186092210184164016176) (leaf 112706183602245)) (.fork (leaf 467671458581) (leaf 131404458745903)))))) (.fork (.fork (.fork (.fork (leaf 141304358969585) (.fork (leaf 26941189365801) (leaf 62129722662957))) (.fork (leaf 16404006515675783203) (.fork (leaf 1208304440340565946931072008296) (leaf 460154348287)))) (.fork (.fork (leaf 138001528610971) (.fork (leaf 679) (leaf 54155709))) (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 62127843434569)) (.fork (leaf 136905775440055) (leaf 4571565))))) (.fork (.fork (.fork (leaf 4465183) (.fork (leaf 66527500738633) (leaf 53689057392))) (.fork (.fork (leaf 455858856691) (leaf 43433863553039)) (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169)))) (.fork (.fork (leaf 1138976170883411369896697168012) (.fork (leaf 4555249) (leaf 123708011454623))) (.fork (.fork (leaf 132504104607917) (leaf 123709622395033)) (.fork (leaf 4407683) (leaf 4424137))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16476112489837125755) (.fork (leaf 56695539) (leaf 54712833))) (.fork (leaf 132506252353741) (.fork (leaf 137997233135739) (leaf 72019286777859)))) (.fork (.fork (leaf 4555259) (.fork (leaf 1158785629216065251710269030484) (leaf 100615985504407))) (.fork (.fork (leaf 92919001391241) (leaf 141303956250849)) (.fork (leaf 16223858129850556443) (leaf 140200686117023))))) (.fork (.fork (.fork (leaf 124801482776643) (.fork (leaf 1188499817268455151218130681952) (leaf 123709085573325))) (.fork (.fork (leaf 931005867666333557035696324664) (leaf 478275953455)) (.fork (leaf 131403384971407) (leaf 85214097530899)))) (.fork (.fork (leaf 132506789388489) (.fork (leaf 55974555) (leaf 101717107974297))) (.fork (.fork (leaf 43891023967) (leaf 57809787)) (.fork (leaf 39058595863) (leaf 70926084202577)))))) (.fork (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 881482221023039860632889884708) (leaf 133605898084451))) (.fork (leaf 451026428647) (.fork (leaf 4473337) (leaf 58384753)))) (.fork (.fork (leaf 4407723) (.fork (leaf 139105067032699) (leaf 124807791796355))) (.fork (.fork (leaf 50064736314) (leaf 4588003)) (.fork (leaf 55237185) (leaf 40266702889))))) (.fork (.fork (.fork (leaf 139103322218709) (.fork (leaf 52642485) (leaf 911196409186092210183895384112))) (.fork (.fork (leaf 57072417) (leaf 131403384938543)) (.fork (leaf 4522495) (leaf 56154801)))) (.fork (.fork (leaf 45099130993) (.fork (leaf 62127843434573) (leaf 57990033))) (.fork (.fork (leaf 4489645) (leaf 1257824460501553204927940493436)) (.fork (leaf 4522453) (leaf 66528037642341)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53286355050) (.fork (leaf 55630449) (leaf 66524279136309))) (.fork (leaf 140202833862863) (.fork (leaf 1138976170440675999679115264076) (leaf 4489713)))) (.fork (.fork (leaf 123705863954585) (.fork (leaf 4243741) (leaf 127008827564131))) (.fork (.fork (leaf 4538849) (leaf 447939044063)) (.fork (leaf 4227369) (leaf 123709085556937))))) (.fork (.fork (.fork (leaf 72019286745091) (.fork (leaf 4440571) (leaf 4555237))) (.fork (.fork (leaf 454113813233) (leaf 767577834835439091427274276902)) (.fork (leaf 130306155323469) (leaf 141304224686305)))) (.fork (.fork (leaf 4424089) (.fork (leaf 461630923525) (leaf 673482905652448238364382052364))) (.fork (.fork (leaf 985462537371051437238592258062) (leaf 58219437)) (.fork (leaf 105015105904783) (leaf 140204578889967)))))) (.fork (.fork (.fork (.fork (leaf 457335431929) (.fork (leaf 4571575) (leaf 649))) (.fork (leaf 30239724216359) (.fork (leaf 827006209981051255601953849414) (leaf 139104664461493)))) (.fork (.fork (leaf 123708011454617) (.fork (leaf 577) (leaf 4563499))) (.fork (.fork (leaf 4522395) (leaf 56875785)) (.fork (leaf 1109271653573455062323789299776) (leaf 46734412161093))))) (.fork (.fork (.fork (leaf 133606435217507) (.fork (leaf 990414902064898750246649167888) (leaf 55040553))) (.fork (.fork (leaf 137996964618331) (leaf 1247920940039705221737177874552)) (.fork (leaf 72018481422339) (leaf 138005018534011)))) (.fork (.fork (leaf 97318389293101) (.fork (leaf 4260209) (leaf 88521357615247))) (.fork (.fork (leaf 141304358904033) (leaf 62125695688749)) (.fork (leaf 1010224360840251973481320742936) (leaf 106115557138605))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46173003905) (.fork (leaf 113810124972175) (leaf 443777786579))) (.fork (leaf 124806046703747) (.fork (leaf 58039191) (leaf 4268551)))) (.fork (.fork (leaf 4555261) (.fork (leaf 66528037642313) (leaf 53762445))) (.fork (.fork (leaf 4440525) (leaf 138005287166179)) (.fork (leaf 57629541) (leaf 99509896421429))))) (.fork (.fork (.fork (leaf 4506057) (.fork (leaf 464584073995) (leaf 47380054034))) (.fork (.fork (leaf 125909316690019) (leaf 54843921)) (.fork (leaf 737863646672391243276268879882) (leaf 137997098901595)))) (.fork (.fork (leaf 72020360585219) (.fork (leaf 1158785629363652716749034913876) (leaf 62129454243913))) (.fork (.fork (leaf 633) (leaf 437468783299)) (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616)))))) (.fork (.fork (.fork (.fork (leaf 57432909) (.fork (leaf 4571567) (leaf 141303419248833))) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 62129856897071) (leaf 16408563441617887363)))) (.fork (.fork (leaf 56515293) (.fork (leaf 140200551833759) (leaf 1188490447982663666200514658400))) (.fork (.fork (leaf 4407695) (leaf 54499815)) (.fork (leaf 931005867666333557036501762104) (leaf 7129))))) (.fork (.fork (.fork (leaf 1262776220732490710621275799678) (.fork (leaf 85218258296859) (leaf 106115288703129))) (.fork (.fork (leaf 657) (leaf 33538661785629)) (.fork (leaf 53975463) (leaf 473711993635)))) (.fork (.fork (leaf 138003542139035) (.fork (leaf 56924943) (leaf 4489665))) (.fork (.fork (leaf 49259331630) (leaf 4456849)) (.fork (leaf 140204577906811) (leaf 4555257)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [185757470720,984185451792022408108281879,120139825651606370488345,8151543455024211180292771895,35850991769249508771168806416380839256494157,955101107435453978611800,3961659608259595000986059673690,958347734392426859696219,1611688953327247546187051329411645689663584,14383355602767969,35857698389021022784435667050666800481144934,127596536630518583405,116292382422731106390126,8451416384296620163979120753,8451416384296690532723298419,559878120757257931113495510918467731,147384471716,8212023098997335974059544749,8151540208397254207411687598,3822993396831870252159535780015,4476666848432088471460022194352,36775956657,38386766002,38923702451,40534511796,43219194037,44830003382,45366939831,49125494968,51273240761,52884050106,53957923003,55568732348,56105668797,57179541694,58253414591,59327287488,59864223937,60401160386,62548906179,64159715524,64696651973,66307461318,66844397767,68992143560,170744811721,1901354979531,1907260625100,127989809984170758350,15624128417435865,15575371702440154,1038482444534174224814301,8451416384314775299976958201,303476245283290184458277118,14334971185565954,1761687081221,65232436786385990002377797505290,120540664076,122688147726,146312696079,170726461712,305741993610885359085577106872766697745,150605435154,123761889556,148996395285,145238757654,124298760471,146312433945,86238722273439383881367815941645631050595296612642,37322139533397152902651340084777254,11285402223239670384301947193794464793963794730,149531693355,297762730938119461884599637816354279725,329669071140211767414142190870798504240,129132171570,149533659443,118260847290719539510,121467608145554379068,117432083801528930635,300707184747099824067871488609672738883927904590,534326899599188483818842233147330895,36429475828758080233953492512903508,244597424051107799771622916636940865878,252573684006177816238196290913606439255,8153984033592630577723019610,4482700129461215894136961126892461298012,8560440773122258826367439201,106551312390378831843682,148461097315,146850484580,1840079802726,959924146214113622600290664,3644632100508856551023087980910,144701428082,15324652449206646,1797660381561,1803565961594,15320253865824635,1031704150026294503215486,145237709186,1798198038916,311057201673539447808240220712296157579,150605697420,148997968269,126769088193474859407,133427401105,1846523040146,1852427899284,121503641340619854229,1834710438294,15223485031092642,1786386157987,14682447462109605,337644682622688423273093138116352283046,121467801659600867751,15474204284391848,15421421283807657,148459786671,123125328636371276208,145776218545,15131114779873714,69235813989854400959545846600116,119089606531404501429,126764729727234609590,38682501290526603175637321275183071092642236,4721985020816235739213540194724495856064,730416145139295392617681729139864373028979547398476225,147924619714,70581075010332554258768285503942,1051739546661867618931146,567179788214572678761046820105851346,147386044883,3693336544184603093,15025548778312152,15175076990783961,300614894724007650577689980837133762204583170537,147386438122,69927305056287634861903425376748,122296565148254540270,127161046494980149744,1051739115552189626388977,129132433907,8398524109233535368553402868,8345329897430965788102201845,126372767029025149430,36337200773231702653907179674311364536537591,36576764876456026471848887013171570478780920,305740289611161949215212099532488086010,38442928425950605496497746457996206453920255]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 37805147732475590530706733854440117640954415920492382432613927164666304353530697242614541905980573581808320707828744109014535912410087529155379633493537628820682042462923308640610579364207972029735238982781101166711291282915339344793237595421364318826196647321581820428999914255040962927925641123040881427725532395201218885055638706210530245229272778389253035976661747706158390692268590450127920140838552968648242751614803288766124883323556620538611670039988914609246781119277886230846224419841124189905228230239713283535547596991760822252263759449419506103628014793063901514434601632050493944498112350675012757611791033715589444851742107526429919974476203754666842910392262968004677398931518617850357780979153326370524043836120710929519615156715038000380564696979261822355338864683061860949344618151420939385151801621441799711177312819268599599574306441147075557474186072139320829838571327293596091267934393711417187175353267251178653888144633898806547674345308565257671484720950396713368520252300047708594919037651131836855834692570878895654556528715574799013780571269909386191901971905375994877046645612388019383755378052232828090519363063753449913917792762631437542831496126596088528110251505752590497805970817894978022481943220908035299538484547480426203255211199112960654391834404182409667710251407678918563286945513322197090518665806581751575603426871849240201570091780291665007323942539810550536342647613138211977240518059064621741543436704111798744165992487372414828966136113105669404668513209018916102450899890593759897725306677916413894628695029889771466331766159048306868792965393367496731799460392437006314590727937597235248183636415980330790919447416157789594759294477417478390364190295998217394174976052759170358215558390779112916494148144135279662751732258892759680170512160320631440023377909025662409186347318512418490660726768441163983843579801788383136472152159638184986192248393768265543605316562163433418834084609310411827937395208584316740791365850081931846915076212310461196576551452627256573130575068233393416270901696772511768829681130352187904824395476974887437483068378136511452261684918076197998828341322623870197149036494231257551274667509509145948840895785578571978806262440870493957203813024269588901750847015399242037791256662235860883419603295850445442209473286074421648128868103530569633969197867856253676818885395796750782622818881803647117458820085383583134802030379218069930371418898173386099288925997522593860862140960248052850627918018060942917153207877492005466360010795088106127030054007709372766315997368500197714870915042501442211184251680416877565541657049368849607707019459780517486843101558449366214113613980294966426323324483529492253014250379518169116139856773264937760717944738132831869330159632968409256017096785542191979257151735820946925585088122246527089004179185181748845740361771602573865695351020313019706727513012270140209330296781910309082654138453234120905944105016767783526680773799950058948897961776864199813549418513038934910405844361086356814871025481693914018165765320698432585667541432648914329513363030567061215425041508847925404036325536043599221265022389726081571186862232343584587249988146826692381762652308795108473550029190983780436177776262849218357944161056217016035909317019109135366228127546071213445222283161871167377658887185071017388781772423130935333757620019077456227958720090846405260984892062339744853940065046629934128740233525593673277041675974)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [128386126751916298765,8451413137669663191098036752,38944454999495923014058473184825878,1041729071504341245628953,121503834854666342939,126764681347112178208,123918058929422537250,124314230557874655779,8451413137669733559842214436,121936281575574475301,150607008294,127161042247548441127,90989004122520579011160741663113041916900956967466,303082807363423605350829432214898610740,69235813985132034476676201386553,20402606653,8533844405090736984523903550,1870148244031,15122317612913216,271180767299596173564473761249782141508,70581075010332608579074835452488,15623750214062667,145237971539,35536663516926800410117125085893204,69235813991036703948119510979161,4736615763168766612058005986942802563676,757350523475337746682750522219097884104106336487215711,93181479624075225660707078188822138465730928054887,14730843690865256,721432659414742996290029622703245380099675493947675244,297762730898501753850008625134205669998,135576195695,69235815202176403069772645077617,69235818830280045900932190638708,147387617920,297765327136073585753056527721607205507,2439313500914829728055489241521398810153607,757350523475321410470682325603019896315335491052376715,303082401606292808860307489078749958797,297767761025218769955777777254577214096,15623756119839377,121900248380509000338,129132827283,679528484558416112003433817416777509577858674813735576,4446932103659464068746516370074,82949852973047826185738552011429001487106198213276,124300333725,329669233399475295934678516137870135969,329669233399454743752807036890757108389,90195651037269009404971463304929418730864561217517575164400308,334986226591506927531424716490396046007,46710264504,285804708894783799800961611401312801466,285804709538530755002259443106014761661,148457951934,249914985150582943811691784691282252493,36696154141114215158409421488903526541267669,2439314162932649477057553701424044519199447,1038482426519775446143708,297762730957926503398663511738679300829,24015571421208787734643801228251873,1798197318372,1785849221861,122296560900822831846,576495316749756603471949587488772865,37484250259842012524943799266415394,1845984662308,1038482372476579113145125,196739374185455023465907422772568724262,1845986104103,2463369306447898536874749225333884751522674589668138,1857798705963,271180767448148981820602349381258842928,140938351409,42269611266746657269405941041074995,117432079554097222452,271180036934751020713509114522490377015,244597423456874819511891398246761239352,305742804907268296669350351100885472058,1031694024579704590013245,1363491271099000420257887667271771736430489073477312614580196170,300707315805657219689894037118908076709269050187,36843219267795362675362925625846749343093595,244597423595527730689330853911855600476,35977519652940279128194646906641864976339806,3070233959825051595828614075231,8451637450077511537241461603,14836409692427108,2504638410930206115896554092240310257161069,35977503702204329709204172060957141612204913,7879800040531506121725285237,4991683760158820886944415486838,39593571344647878042649500664501113,300704310041664075979732150020989155306077524858,64551321932034098157970662724479,128386078372599272321,8183255918123063861530694541,8156659550091542019687158670,36946601963168025867518465199973307944899472,37186160749480366545796680923605272765764498,37305940142636536884935788785421255176197011,37545498928948877563214004509053219997062037,15276268031677337,8318655609919902329097786274,8238866505825336803567178661,14735224557114280,116553446430274065321,1200341535689104328945627739820376253565197076204524465,5358039045545741793034449818547,124314375698778887094,147385455543,559878120757249813249022404493906879,305741993333568655955527711118776996800,302756109268357790949123406037922058363620922319,4338039321449963725856814863312,3961699507091521129016755229651,4337971620718603565688125330388,4393114347893763500815396737170773480409,274454940333379726998606816,37971137029051781328765050830296033,4833217761362263787724288037858,266528063735506930964549791254217921507,148459983844,766340221607808311697215778141785238861639856645051370,123918058931033347052,27941329536034631775756947569162529661881832412703789926765582484219466751]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 133340885123151929229955396642634584545691749101586992169376530606231180477389011164163642064711257400686330429845804628421181992384088589828167112859922847887827496409503627298200240071328193179398493431469127634736092398210170741193262999102737423593589161511140364991277701678802502091582638659609153604285269017789567309923599045166263873741769365426141468255932687993370468202070383163029902162213320441789599638984866405429771235692856461454405215938981032419396138110852052946540936196282584067282203793435600700026063553945631984716609077093025620902606390320626060988751300434868764986550887641497351733176498794782901441357084918566320208281259766202190095440631292615841547474095263918572986303213717838943066991389455213233743797961285998386600695472149605888038030216819386108722868893348376026812388764876772734477828215845584008548802385502086772042659970874358567832886193438017456907922756140627935248897574990776359601671053459123726793574728875948756773854382980084537657906969618173330178256892909961770081293248177384675113034498009961388962691713181701886602622151412286710076185173428373044383650765823519511496160259172578311673833325248865279842148092850115658903624743785054931902051685189195770049868820659140462459483806265602363108725582894008454869916400098970411020070990706753212332326077227246115342004862740207159389345538687647535930589694792096754592070326849235261792055752660873791503752460249152351292254256969781297013836188400369685494437771780819175497276694768733400120243786179147588181431037061558749900872881986401960714722475251231050684626624899027856371411906824066498089757363261115199233682559079616785161407567187610934008007686303805048890940243283260885682760500576667486728736082495425282864836106845287272757132366739036562956532915110147079061880212955205059882204381948474292759206016673116909133347128335689645824425302746038022435059179805988650458833010421489940981189315089085185107248158714764659037241821155688348158629307525829204987615646463957715527413624515433993276556322314536972203006599551285828778463514385225543293203709626693815381986738227240102659778441616534415101896123099153873838266013942105497153305769915679315939883595977717002034597089666931338120240807361358689303483641611047910990527043738192872790038942099015318152543778977521744947875549234546125891054730493779174148404344285662267719353981817092626871508388696929336241648804146346145770951803375173328929720746571840359298887668566783038840578188088573355548709149232261735517341809742915296396498211853757216752179935335617274329784996079182521921247538158229292556092266774086707044847656039254208360727447485695673099924174192165145480985113968925323959049633228802977975033820190479325449628875498769050709067887566835787979215098911420792657992599024039254198375659310922530898039993250512769135458540739930318523904945524988065352051166017496369327710160948789898921363095121672105348626663232860217993857923048978666166357125033572439941233160433450236578224375614449600118926260994316365252457922458289692280128604735737462568831615495201310970803924600124832449660610295591179099359802238548673193488704644989566145983773676446071371362375392593052761012718792853541470715835375679330512752661448470206470330907410003538567680135228936253870452279998972038756017125715805593857837999388548963207216391033562264764889)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [15543226270400883356054631669313390272984706708564611472328199999436932267230946759682,4912455596463784758257938600963,297767842154853557047076794422966359045,303467979844908465599124490,69235813991036703948121926898699,20179945107822791441250366463852406020799413575670141964,8451637449356935600889205773,36347989608005851935649620457165838,2931588308253025844315112641552,297762730898501753850008625132058186769,29857420400348812579478538015904786,30506536735829361033118351235912723,40891873363221060489675868710016021,37970849813664483375029323816408086,36997363477330665144080504037938199,36997413008230420575052420924675096,24015403004543931401038843736167449,297767842154864438117323086832750040091,297767842154857184562459473043582358556,3961659608259324778411347678238,4516285764802221305012859180063,3307908780684086572792722691105,2693854246634682870958395888674,3644650234838908665829292250148,3248480404358026903089244673061,3644650234838872628229737813030,3644650234838908665822849799207,3723869935610413541557664486440,4991683760158784831759117456425,3723878398533908756920509666347,4516285765982939033117445461036,4516266421989107470946063881261,4516285765982939033116906624046,4516285765982812925730270483503,4753961791930654664802058638384,4753999269073784576075503768625,4753999269073820604872522732594,4753999269073820613670763238451,4991675297235325671585865274420,3723878398533872701730916668469,4833217762395335503453114078262,3961659608259595000986596545591,3961659608259595000986596676664,4575694797429831507103957062713,4575714140242945341170752361530,4753999269073820613668615754811,4753999269073820613670764811324,4912455596463820795857494086717,4912455596463820795851050587198,4753961791930654664802059719743,40242826342706877899512577476957248,11107018054345552226680508951688139331301643331,10527187777519456040206032219439163946605876292,82950254462697279297294167165133973337140950111301,1377612576079061326208733788304988378174534,92450015072673064780609194606823472180677041984583,92450015072671070614096963574587389686930600891464,10125714474249002219938788087332641783094023241,1367954215628293306848358864592994739488123484989822034,1762224018516,1774036620373,1810011362390,1810548298839,1834173502552,1881960846425,1894310384730,5486784809631421341623958738011,44785719597174923942692205560665180,44461201043516497215909049540088925,44947978874004137306083783570953310,44461379309302662587322272380752991,43812421430149504133847051557016672,45434994447018386152554990564086881,44786076203709068153779755927016546,45435113311025921607346067968169059,44461557650050641426996599906440292,366887698549772077062344155479580447845,4736716620114328340358944851130610750566,4736722380576216223084564762222084166759,38803245693227757678421519636638503999542376,146312172649,5397653126802873961831221793899,44217812128272677170821682524656749,44217990394058842542234905365320815,44218168734806821381909232891008113,528804429274476887153904025895801972,7883151592712914041070687351,346276550036751212157670131024632616057,2836760639152245844196677129530331121489019,42269789607494636109080268566762621,145237447806,145239282815,43893293574614250444038526504080513,43893650181148394655126076870431875,150606419076,150606681221,150605370502,5556109451831402637018309694600,45515886342906384077954306606961802,45516064608692549449367529447625868,43567685481380364176538565123380366,147387094159,5437267208060006130627993769105,148459918482,148457886867,148458935444,148460835989,5476881289317138299424765744279,44867027501375695995801217406473369,148998231194,45029286778204909359192795416761500,45029346254945352744076045538366622,45029465118952888198867122942448800,140940973217,547221897164575450549104420306556066,126332283006326477987,69235813992955435547764557419686,2496253717708709411391780097067308848519851387491496,124314472455802131625,127989809983096886442,8615846824533484254498002091,118693294010553799852,119053577582696928430,123125280256248845488,166441856444660025612666187700173297524119804671178307638451,36843219267795729181776880734129774940722359,2512330503328291725859498328656692677231942775706809,554523564621893003380777224298435771,2512330770937234108226976027086197392727818905949373,168648703905418519865765544293620334678825804571796337431745,124710789224084608196,125539504332078912710,125539552713275217096,4586521565253371375722615702271308928203,127125013299914675405,127989761602974454990,118296880485785015506,119053577583770801364,119089610778836276438,120710959421247788247,7991968198422224904444122329,298652527148523973215387140245821236191294493915,120674974607915554013,120711007802981029087,543652193074331871110774166021543137,20179921359580829014901583879822894163418195331060438243,36472992052585609469737219363277668569781479,2967424424514961720574726897470906058249450,2989202495997901782236382872346539223782637,3010980567480841843898038847222172389315824,3021869603222311874728866834659988972082419,4476666850645913939685159310581,3941850149484205748954369037558,297767842154864438560189090580207244535,297767842154864438117377160818630595832,297767842154864438560189097180766672121,34238985495089327314007140776121595,38782482959815115313539482408293629,1611646414137130074417645222943598145803519,4021087984585618641893055468800,297767761342142300788023589052633584897,4912454387537766925862673224963,3005544026357473576047363135114132470994181,3049100169323353699370675084865398802060551,2940209811908653391062395210487232974394633,38803229741518084215638617454737763683702027,2967432401262328468139465179081774431311118,2836744687442572381413774947629590805648657,356911753345538916631358250414921553175,3021877579969678622293605116270857345144090,40242806535668758144696185444013340,1388512248159575844715641113946952346637598,29856826167367814509814035403674912,10750184348445281331092560629594995633025979683,294816733640162257214858011735811739045695952169,7991961705168306560635376941,294816913309251991470366720397604463019311600942,27720473550906207704200304079944026212137223839115783402573304794204706108,2447661063330048512720323292452462393105862191322431,19721992341941682805469672339437155862404489917996569925,1860289492856267417550381513152081355827207022408167665533302875593783489538921815,10727094632424679361886350072261771177182905094345273288548969190754,69909253375505328485190044751205,8533844406189608695457748327,8262774666142148477591557481,413067244629244281613741393038697098207192046178864729925762520431,20185910958844426349374357116320864286497180202012087664,1363652269184005186959063292087100781555159748070648618195981684,35977477782177193123574774912482782891578742,1051738321682768973370750,38802234160703069720050854289918312078742923,568949567110239497726448377653204364,1372490428427429633474544083594977175869031864536453978790139277,8478009210553279853588747664,7879800040531506121725285777,8615847119681389467405227412,291121621600943313329662244648699139479,68344497162750221343874805241242,38803229740869007490613434010052008860882331,7965372125988961606546855324,29856974733472189069246165476152734,317876058045839865010221306329915910777189340575,304718574845828485785578549245915114176147199392,308643162995478674908642844138176072773156312483,565232676908339335781865885956937151,2463367968397736125478385408819862469472724296242626,36711272118320581806446543124420628863620554,7965365632212632336587396558,1051739150345117590459856,8534839054684247048303482324,763345603682378047666992959920661067915552642237732318,536331471165347983835383558224057824,104664517549140846507665607831056818354871584518591917190354403,168648703903226267409769189916314807428865936326774380140004,1381570501185185723731062575273387542053867636774330708833441254,70580908382810644895949970019818,20718694437262579524004765743563422104604493968555742705,559878120758468183801602772959041015,32535322462355480378041288624575992,1393962083591657975272665940582864705295866,366887455121130308600791643515655132668,359576782283967649014792691971842217470,319035409532231174160584104253708047871]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 69964783901890124591394977746415996518402589167122508720711227370056532773520637006386384356892815998855401988279067403271454131302810782832240036576466312052751852035313955289814355572752495597938309586652223724383971802074955232923757815834673898452424323180708617333675887714790559497280678775025965973098119758525365880572552670694486640250642985105861683896139555053494769127365644711795527169721740032214243984298853928181774715225917799214229848779926853845793850113428834552559060422132913858038406513843175758741006267323237884282335874037911414703311154342315384625855896728324256885637534033316742402472234934157752694978901760841159894812416179723076115322264262279739078564690651575401948129685020693097918956078115170586651383158936134808089161430523125821725214392584773085946449186401500040420392527477234737870625168951851675363032630327271467239355328449288566716125604756844927475124382334604055257010474278155120283154278763755081618675251381832148423405388701056614291571370215737881351787061547256302979886641936232938566038255359900900692445183178717590082003574900617500166012288547221684714823000340370729662743616345725208785404142978667324309487545584604409467211683663594312587388586337691823491498419169197400625373229166733963555455669931516785414308704140035493694859377033987675001728032654071097498616118882459877453600075739918756258822902361234336599409499009097951224062060538829696109473277283912507142060767240878971975072291286886791316585740880955574093281291046399009698027031276652263746760375031126027443142094262919260182337131991623949667284043281734406954283466880511908660703809500562059508541982331247706689337807000538667622989773431421722021812571488420674679178723617494556547652068623656525758166966801114614941104925272759983551591119373132936421814606987129895610868066457109043990562314565793729246035995058890371095767856434198551235003943360699625369323765092079131058292012046780215020895692590362179095068131322477033219304947285345584123836848861214963529498891987118523909689258260737248506006690197871681135690881868852276074893493744741309460922950351732396001742328379388957941251749474671761598604201563445700964534790659475660884020098531977539561720527483561958810565882088212010468468962256843182082955873537073957040638244225398859252310047001306927946729802063277322316808735411354244699676939809647063843136819730149256202546275425183738972691981681732015569416659388829624945075037818549658702058799261637653963633008345606516411699375530715861966446661160923441047374061992890970034236113238799059982050750403897241386952469722189688224989004038859055456542423482542946548385850490661063517589070516706408408163072425484324252836295560587651020432656185687486087128280443925198190124097661344658497822587242234866904879545596440071097632168716069248482628417402548083328756541636362667078400439438046392158871486387414308010597057148896414093915079460585517220946376339277175601665628827713736660971431654144277393034244878880317624130756018971025021565089215025734324240413072357060687361758039286004712222767080573543767300862539513762410254115202836611784126439763652990982131775023483804342921307593724593133453052505599987574344729820156646099819770355948454308941406316494016825175572833559065968014519428129507854471817750314864941416361544273042563687525267808370098841843100599341218861309783064534692553563807196198781164763087879922334873170595894689690291794122365970154777707062842897576228888902206648016120322834079031425040796202697929066235799708958351031979340504403394896604280675180820255250203049705022608796310523006646588863742630121831881023162074781074383173385421158427847763150491454001409131143494896976024)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [38944752140164938215969236926338560,36472992052585668895694808339989382037313025,559878120776602071095822210579633666,3010980567156293577258751758876491555902980,8424816769656296485252339205,8478009210553350222332925448,13756431343044607233144216942736403666215912178257931703821,20712726762441411690649444975039088747602550335071163922,29856974723800044138097053927773716,6261846796260381300848203677204008350761544537439977620496204288624373404898845,529029348126754341461529853692057118,528966688551307135570590763212445215,2504638410930255651633488937574980466611747,124710498953014875687,1041729107541934894618152,7965372125466544049503442473,1048517509358860717889066,69909257002875335211928843458092,2415424210763712664900197061250953437433021700609582,19784839833922954950223866040240825087291728448427497023,576495772315336434556851234006439488,8507248038050211569595913795,38803245693227757678421519348375142498997828,8507248038050141200851736134,4912454387537766925862133175879,1480962033854423930632692080680104357893705,787004677630720081713821830563431337640491497252820618487661394732358145626,567244099596145945448374876422084193,124710595710038120038,2504629105766209310339425597183171434550914,37403100767231881279788628933219971,19721992341941900602135886924655322919983420503027193476,129132566149,4565791277115548464904764069511,2604337348567827428574917052485071349235388896384651,1354808666516445528244534307616977230412156633074309179442828944,6448026649265325308282228921886284998166685634707795856570892174947941970187924,8369173125208409307160057497,68560266232999867395110442210971,1309861528508219086112880831505665932816460311896257952636573349,764385595246623956326304186841262047629406866554404169094987305917977040555,4446968376157265792581243442860,4736716620045032713559460121333972997806,227086120164846176077663017104194409133979492377464712238269233965182541207216,305741993521735540893473452034923828916,3971599401071679767019979740853,307071221517524085315119916800511415992,69691378346002108723867739035321,4677450348870318467740678905837886707393,308768000409546273543840592496211931698878584517,69909260629505039838295317288648,11391564116916058644061437295089120908917456887754643673048764487370,4692071856823952525224060317288225380051,4565832383102406774290836887252,4451600379708299799223164247823108642519,572129797189393601766170580343594208732456005688661682035871817763884390846978716468073978900951675893607145938172133408610074,37484250236870208234870812166821669,1508699382626204477849620033423121819631508835466483494,38944762048520955705412350458697519,4722649634814009722272059883210698725172,20724062171906359864661926031763133905886571238644324153,297767842154857184562441458645072877372,13609997211006089767500314001567217160038047202532706490174,1393962083348219518245216042891801343301442,93333026769204841153026634699959383349264519415876974113755537418524505,69691365044866163489617900803930,51304740085845208646929783377734732904441591527713388653397403008390287844475672418,3049098839933009493851878778757960548816739,570911811031784087508575155484432228,319711151349084835934864491592239496728515276927034720980834270813009776249321313953530793363896585343147381629760277454591532722162866082,177461643077451961590700663028316444927113520298537088012184777946289310205650474683973527520669814343469930541072940332675627022800080626604803594199,228111027885499949692289435157452779182622617007079859819315201930150454653240942350549202093578202,314531178920529836076857697704430718580282758359789407024373921270372422269603794754708244154763625566022531232803318156312446616727558143]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1669139318723773339159830136195649637585275247551821969663801960755488886120627747915339224578687692654498621774978193096943449550630567521267525477294802451142424733859018898611744891584240865984936328057141084528965394427982322421384620611664938856744771914042546620824176414290200030629751235674016555178370137843964092626286184293481523466420799802156785607706962496540106156113736423867939545873521775299181230624981312936239855987243610908891986396727705661479083296633813072339450266365910134944959751952938435231886890135716282709445201670626182475102155496617311252830610491149218575665297674322656963981762841633892370424667591288745680531461054200683006258938565703167905457352948166495684237169087522651102004812114172564831530540291323214706524165098697424964578938271097936677539905756678341769815107709096442897959577445105027612024114600317934053453066600812391229575774495096087261185419077950000227648446981298319591951580425799086859151934351094822834073824349412302760637902269426325051885967539147241489752663961636637940892281596346986814062802122805594325870681516773782161284265589530453972056610774526267599358336318143971534048133944298392193351581127632830458772932044491571382745940136574197771929340328300066726532774384022051709683912912456613256159977761077406989283032285694399451838408145753070953275294069599374332356101904749198357409456967638433154694055779027507843905234086885781502373158073585083512993525982816474057977079696738555267224274527278806621708573418147688915505976015524319271353408402497605789457636042193912742242052001244887014382076839146970952388599522413595370532678458099162707858910889306694171676904844888218746375916890326132723016982549553376615263995241484866166476255887302510354330238896931989506737761985691073276141569379405197358340640095231351909618910455692326178707441087766125267676146440878575974903522198118629101576321290614114274398099771539493608448830407427680308585978289403951720144072905438511090774597801796641933312465596479048252408333044974115408988748321958325823498277635094622983915679189888845451858778240548144741927970457359720734743951716895469186242412299932517787625850320831259828602391605441495752481345781489252113716971239084586433618467306723467390289002212652890044786746329230900906238913683890567260846890994839503014372007477323541138551258699613476171830594214866422468385665758771932884125980288348699816768077333958451166802057333322716563688510906896961651790738132439199218742269386877758270347565390180727644989866401206577200170941366190385457332591506400251718904378507373820062149892366151582823252974207660607820895711329772323434262372695302606768076177421626738265340537518016131680949479974688211211020498378961351506309997213159696437972584864033717750865889329704464209975464729994935401416936596649355169698839431948651165632502086110344089133054199479213194914638954988487539500618199733557929464065222966115769167719246606129444860887687106671256231290929299011984278854230894353458655027156663396851085217492)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [10750195229504924530900638385899874640948467838,10125763474909838835077526813420238141982349440,10750195240802875717239515895265346205591378050,266530984253911661549220007126994262147,5437342174301557785908100208772,317876188716927786628867845950215517285981264005,38803245692984348953718776250015560152553608,20721706229928632769135362868149275509494318279295408272,266530984253918915104137694902042499217,28204927458315306794904973970456947759130884380333676082421028280838079516105747007295796517024,5496762086080466415615059859617,1892800640929954556496545514547342207907678172163744097368543212057883520392598550126810672395634972865,32291963299984711450412002700368066,1040578156882175212405612462681572647718010229929205697964114393972561469829260648440784054030321923123815974541543,69832011851405437142615940422633061196018599195836588025646603717853409132409198441630574503471387840845076019020396861822,159870749014736843836024435164070318664364458423714725337473,578212478032840907416926284342532482,1390617741962039927327384981557012019734055095143162953690356111,1050913946005047601321426761002648039732682878469643013690915429102881588104952616004998974412440560423286247365023,1309661175928724224704712194798759889924780854073985910687504801,6262785655010401446158420822477384343136829642676108379438482516204516762720674,3442984005156507356391195712263278345005195677195644562190082252643595444404797443967916462,324351753429644615262514082141434059183,547204605568539277977571172072200624,570911811031784087796875900380322225,4722653366836945423611607140072548800947,70526026479781165256809217689984406638927562087794423563371613713455075235981278499420841382094615291590776261428870486465,93546141333343666349044102003640924395856260504002,51814341093105937321956811824328491666504445995823242346609464544954487928364374480,38390557897395747343161593422927558991552613329553720003488855964330694104028898344157395227842633097468157580407932057539694238472699,6140626952840028050909787277639409516383777846739749685151527045287884089301503]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 63528082372246841835825684389674627827506702791811904609939565258261947697705757023159054692351917708134171516530040979921573658190435296597703971246447258186722801879576752701952031116028074921161213754172057856659985710945867313890548206968878288316115139878210817381859166976379615647227257923799114406210767126342890474799813963938835030683798271271197750583999161067814654486388386829253555533514032079961179209592630006549171694823993274006021209944863570771490215896788582536825100133465306975841465383448492636877083028108834414948240427330398848154562439152930899440523447053975476050355034482019396548621279971506870392642377334568798421766924386944659897321196336320265465002284776784741514119914525971030165180370034237086682345220187408361881649492026376773969590499981954507243505748371077981841466108896253056787998277694645888807020519604666708123243936338667859268207486592371359229480140761158799412172749395811500494925823484011680011901137872947385235172501791559602802653097343307783153631810798818170844039626153511811560207311248700642403941848933097872996156666760261063624369083468027154387924957134861915410995214902795869557148608826252005404422341335423048679912929867648564326445476271670571752027698141924753194153159650971526399813127917233025214197479260248219360549472991941164085385847438061777692721255079933733347117570943277024277978204738005153701278553626427332660363529914031590077413767111544517232853679532830913126822083075058191523132498122884699525497719696948527240991619359008200827920191599641522177160596932325799070631396278725065573796567652075816721992222167046069631888558059508156265205112094061890531500040778881220323382660524558817950545896930023772336586718052636693510213220495431007165650918965627816810258167512574202226242282856763298894622374727009645149834368616088806734001770947054372587626036401484587501654533029277474252764591549335465176374809716962520528926663147901279823518118718069532768846899867108021039611359369934455296900729297391508983614289748783945805873558558111715268704085702443657968121171652541226531116145802773911166057420622309275644337215723791903986734035475967808864812841850732536270947062713655805565169186233425786241178324079857182674771547451430183586510469304923137322771953647748175080027296904081365287532364220135121560732933435124018018266610666738108599881293694248939260277608276137942460528680833753588927587016395317363385938790874459048615234726691035490009210066795175244322570054869228065171872171124078838500343440167431081273450838189588457250404025596653159056958756487051771523370645970669447657985182089784124847867166991578927574491040428507871615448798118890362749284051861591272900761262678758000140181756165432531624662151856104966339970078063497133404555880087416279305380743356044897385566730275784080)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [93546854984418591344723102215126446600463352699431,572063891550835182415866750792820446328054461720798690681109849502447955189317659747267988444700803045236304561804607660071626,2576645504991296391692367686582568555072877532783264326036160814289306737550248245934557765778549110098838868375844752509008211954737694743317,766330720687396234763624229790458501609437552023345944,159870749014736843836024437841645491955813445650727684905787,228017724356970191847636583023415313280329587548437692767356166934484887709737528524414190604098367,572063891550833078084996449879727512929771587169463655018297893011676191630991645555882045611279081193305027061845235597417451,2529505155020585054420426091329334014980313973169139,4686347399584424575672089067135245282013615502657547069722191329105039210955859098277206317142976374015011391997604102051540868094,37402962142130573024499836073778175]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 27792249367893180222100468325264306753219874838815100479314495901820140448965638956734067962134883954575344234043961185216639345265999104027197123092214521654101590400899029918635452348085674007562117038670672962270794784450168457906353572369214777624788936433229120631851088078500094681992185761799919800732249982662200718671421850845699105830210348935446972124563505479029447661477994261979523528679857437073767248776552069836837551602259625316461167882008603318460740481960531229456374873571674532707461807114734642869958261720402269805766504134844330344900520559839467066463351926540167819356958541436337544268792444186373009693764057576765855088616753631877095039403116815583979630212835552269336893262284692777819190178067664636541911550841191097175398318142446883928778138945355560183063511059495545396918032458280027280573260831094069135699191636601042795246992411232172957043408201204897197069893743749867122146667843284711743054517046468708875144066512769711288818595139251601727698139003531346322411167083988187782096477514155898517332422421025573819253513417006980491564149666291602274928898082741275737317388599675830953897261098475077872210993591538216185875861592031358140661940278334571768097910691412496584232282153462189188532147711860147048106947254345312708274556377798691509973738689354828137716441024745667123664093825606909008183820213876517375331947637086360536775280440076006926724603434913246985334069376923933768076618787834076481665843875829549391832663344213517628722748986498842552808271177527133491013481814583420449106445196722544729810437186403669286766929338299913435505789175434365751441147231467025272188432661065698683846028576902318525456426004883534561758094622624240861884579253040944973058528633701549735766016920561453421517886208728062722661889599609189007565995477374536137960135723169200901245951946944039670381187341733347080843530093975812112138456788858535599383535244207008288692646170865304853011525687631872794046586375381128169304086184892851540548466832145442450372454876494442248409163651998280571361913190064939831950802552720992816296947265529716841695368599504736343005738967196517013487598373029029683444627065395947943091709043402735573811741885343181445901884526606462710033818572578844389517631194192550606968636294768647971210662860025447932339771894823572106395297533217464739789252855860577671901243731275052083177638267867561666502131283499936894343201378299524738580558174223954306000150312389618783720704073297043672337632023729017572486745902579865006424958601838177233771854040908608066319283473989463117258357753874586489674331512689381358050782233834303855894132551800547946539320808361427445214038238606362894843262515334010052502708892301119775087163332907360)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [38803245692984348953718776664379711219473571,38803245692984348953718776105847593370557605,570911811031785120832558426624695567,8524415509204765276198234914872199853029614159648020999224438930402027481983544731644357239193284500912629922637389165,2439314167151420385178043998733847645298030,2967432401262328474184094277154920304844143,368881539929346556247430472147964796272,93547211872566346766082694787761978230197593415028,570911811031785120832488057880518019,2439272291520546181833897151003737662168452,3021864282415640567673517167610875816353157,1390409297895885779136572083589702942048679384280416673140415884,303082401695420864911396062368702242192,51427927398621752153912066222245836187012832100377081271131549,432720084389353840742005751381810257430137889259066929438835232539185412319998390672799,751370059176776759997374458421966450526454117057469864,421300193112357495240718814088705245788679932633427544513494228402,11391492407305896451288183440732132285619158667153734767847059594679,4599941688952164293768951026760101073791226687138976863631470675867595962163448419482463176664154772507713863224196701627,570977825789833797331625842996747708,303082401695424491688854906256226360766,8533845291507447745933614528,50423591120959882562621525487545348925663977171820125572931021,70581019604872646338391249362384,346276549967455585358185401227994865106,27720473652940347258385362199974500668033475038974019258301178711911538145,169746999704830523150423430233298199613990329459186967092707,5546280896577899459006290206180,309093609858368444345368785109001724952629662229769368594427367856361784310299175683266289111224284844918888852463077,122689723878,1309861528508219086202089272769044344999573967291611974933257705,69691377136631531492494957649386,1419776810555780619226992627798920455199463896075504392861295167865635927301687484128548984055382634227517355248681240468720365706733,21156323096139914920757364110399484223500914658949630433918014283606174942483829162990509752427268242247815010793729191681533,227086119760386091397421711028419757716233129022554081564051114946854484286975]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 617643969060556848796202472716803625008775816967142931307519705146312793819488052297238225460032640243024011609812585467319851719901328876435145576864294637537554040779865475577611841381420597057226891789166792897266467527039683559562327874489719618078374215606906843456534301558505954100049460467428597106304206971222979939693505387698794798550250112683977773953960791282272722141647472809558805255240064900369044938486606933725249895357899541611720113665226321188125636764116599507067752215981688100948399007252326348300013189694110246798180816736603722779587198416889961751318106800196338858797086968167167622378164100953530795823394769370214127411060934288222836043563333527781273653130169619195528660387580199889524045711897922600891764863535261071211332550394327557131814648433990040435915100044584858574394418015529109753424891423813847790234029661204099287623244040321708116962797835362565284368095585578407230447823312005692782591056093955976101348684641851476539135347523960760807758322488022226482456686971652330411484902307629948720053636746917553572421242611946243659371722788150730764632015569969703237138986856930140647124484994381686950381103109772755659363909814297655731243497167934588320109090774592265739435608040919066347579832092500806684256870005668731500738168924710033402602397544733859961870483397855022613098795408480624032181308337386367824638683956635231748194748197843256412243001748845394794463706459880488450182407148089530917781796416797321312704070519215248143249757202826411380585083064203639226467684140780771645164297359090448622038465548880244159321207975869998855990340274331194050044949934901260153479050680381342966324017123935807289460204856504263824588164567646547731466515867201664695302682656129069018970898256475450307006973914745253769693914379236454269884077538069383146752322751342135451168536343805344231134004677520010824276819232253521103153801626940933790568279674761633655349650217406193968531358803591563447964175384804143389485591015395351518173448364330870017393852761445625238784859808735833446716122433773213056950456679463455944370128986984660929768931530066213793773454386004555559103236149569557739671932828780822487618882307055970321621419196641555543791142646637289692179556055245239148401214287635045341072804230373594250587389314683273663514127290052243953411684036071817722849032911923540437068049194302496799646654247755715761824191806248714562370922762440278176551256653926669144455494369460557928376286237210683084341436539747608580304666168705038811698963639768014028166692376172683375011180628645826508840186549238591648729736952611875380885538704181792087704174501279478214709893458932101534297346753480319184585557402902989323942625698517227008698070124205985235062151035356636402166779521820055494925457052132765284464597375803688137054845744516182164466794578970464)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [70581019604872646303198287339009,309093609858368444345001629736172641438243662585102975982046554859146946403671787934902847174584576892185324757818894,1390409297913844711256094218648589821273097955469664310286982672,4446961123782957737723094507025,2603980011265027247874289103612081790124677924920853,1390563038001208061875342964171568098318275649685976320028286493,1611657713954298099250878494132023616184104,297762730888598233683335595109912682281,1892742268885909922859557954951576937647859454301204195513395458320917842774540387574840835445673271088,11419114134967865321017102849302295969125113658,25077333583650283669911878862952828016381400363910057919299751251810436465978000119651101207916979018620515170582600852105670286098145142,2532094851959754296074253350806874920012135120458217296301892719611959424180527498357683057157605907865265799059334078354,309093609858377406058501026696917652847491986546385259623250096845502397897507556438558925303871679910065772907569059,2532094851959754296074253350798726278662092078468967644026448276074708249874133480990475412096213127604673956634907746302,10544832519685995402349798394182754131959969989242896097279]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 8627544574664533556114623075294904247789466256325359573443279174581281198987505590159892783691086649886494750140070103880828823891003333665638455332635632435785812370718380032548726251727766363484788668638596859822750155694707503315695622457097972088305416472926803052791215538971967945753575134280353993707531277157200479134085097611641333736532608736811435930489046199482759493680033619745199984192294952409279614054465797973422250008377502575417780350259938784574663104454324156120968930718301835513046140185726921416150908843945676408905030969863436234074497789940333593546275159444815595644336167773691345862297964948242224071525641832309323388176203842628200235951626476662442367230730378996141850205683646802309396750359458568614473187695368415992059274022293839069912630927879549452780748974323099574625263299214339752520782202766040143023803977127734503319405693933840216603934480045040847155292070558278597864069896005156546081528598640372775321518136685062437560527152925927216563345243046653852797653237125480832923082004438259631520368111990546424951079549304125802333690675725225590534716375668697144830523859628658141167495334818992167125545028994201371869346152360057251673357885395934943218173252655997376984795026507914454964761288155270774270211014621247068716578705405406126547247286068721314714560220902046366809366699582857892278667635965610973225999508701476552474946416372842941827212508047007151478081609367307972998560420665920107330362023685773688893340481763687738908774074287530920627744773356425259287605002275487503639641716601842106095242742259435901530180360317330700776530642735207095890134050228448502326244352337073538545805337757651403960800247548905043486608884178402780042963318551366022488187106613742829536456888342456067943846175067154184060523003558213519384580643397320578707319077677951442580586473381094694311741345900285768453782153575006766553966262592156573741637226983821971398297328784039589410211013112610736822748489945272706356338103283419685304641448670109302236244237808206710113713293818500370459740298418442284160784036739400890819441873370778119927738290389927279477558064356497854981631075399894365302070889341540061417774600197802992559811764268930964958107567443956082459462542951721303306399693939771046707531900076061514654341869417771495077607772334533450437005738550184435569738018364170739359726202487803168915228297689324782591857299068420672518084135380552514869682423934405791741644557344899278958564942156504547199614651862138800494759336402872775861959618948422400165569591910289946549665419946479497756992706604557810679666373697812226753948692417700928768071070957787713007035773578200847968732851604583359432361252295475387916371505734776946128034627223242715302015559202751740406394607619285737365263111762)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [37731153547164116741333206754903886894316853262021655500329227242112481195073431202074113026032746870998359449764,38803229741518044597930287319503132826181797,227086119760386091397421711028419757716233129022554081564051114946854484287660,2463369306447898536874749225333884751522674589671600,64551321932919541884503837483185,36961721270170236347039351903386925824843962,7880733741073656192465739963,536106195769413518029497834223542461,4753999269073820604871717429447,291119349386708020956235820473979609289,291119349327285688964126331932235636938,38944752108731538470166599983669454,36707063115356751601392949715145235357606098,1363491687976698190085754198604856790509891507235257946187342036,3021869602897763608088399082635996689440982,32453885830527166342785341260570846,9144400007775491243421273071796042681582362853,32454083905769155516292615970758888,2463369306458787572616219256159842276107475075834093,367552068663488640325878106104172781850,8615833542823565050775150876,20721134342616278675447857381645262219722760241438368039,123125231877737226546,169747530142234374631248543139659884265062556869561881305403,2967430405310508553880243159746167185711423,93319691600272309985501740279027790921253252076641486819250111623831875,8451637450077722649916711244,24309206231140994860516101056755233255442981198,69909260629505039908664060518736,1354812982023880568596364531583274383218073570003400152699314526,24015403003335005581428613681815929,1040427758363174798428078347176713147079854491648151861551044162421454072461711600031064782494688779990806080627162,69907498015659915682935819313631,69235817621356081910089396625891,70580937397474190655024633324009,70580937397621764607614309736943,297767761025215142440395098633961218544,38944454999495922869927883089682929,38944454999495922815884696419607028,9833242758427931755746848553231612156151940025467910136310,7879800040531506121725288951,3644650234838314113696827482617,7879800040531506121725288957,764385595246623755336466970496102884657631642484300480798432196242949906943]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1996940954616796635697034183244325133789109289122589903279336383769801615320736418867876982775940025292851060049223568726403840965522354944110036169443632492244237087985818324880458323044307776089196154405888344484789026330857615593727032417170508290758314439243228065686259277389071087671488150460000246484025216347572854424146716236433315334385467590552398228904939365129215561031590316696025125860059089601300164369188495998533792021267536982150990148752198092299180996273028005626052419942276718121396816070986680600068740904758044347534274617059584966552813881543420890207078289279316904778252357628034948290789935760202340801979924884529223599004845403144925646561142274972610580386477658384438724711562917521647750082878676040694191094637355840275439052769321957272628193777065287178973058617647830078146504643905461731347508430795836103930836055053513355326730499287553859308774004237106317366628297960936474685595456451661143533133000778187640486301109200484312488492255532619529520543607727853243519264104935107355030640304686387707222439176132497153997528771057483827397280291854450819633970042691011478414344928684625713125796205811915853549391732916378529869709474164101606847366916893622408521020348693683598652906258422588404349028240926784104891119971313541209254549757867675884137563969735213312861153189968352237781165673398567129864930076939157530492136561593809006077800502487067058831354998486523388926149165070565465760359408432659835767010403604200784520111266272784656248194003483629163150183784368924018456682988382366770600405220477303854802737458967621602984637678322787872234989749397536771407901451818476695055722780672687977437527946637465829461603760957502423008137191096330879177139259057945332807887968550492278608957279474356166075107543740815337410524903548402237383640042732931303192640695925060022885172077768307400293397779173551217454067721426060497858752257457366192943855065043105939697467717979399232671579103812139284007703811346916954067695132984905061599594339359674554509426714892662354432195726265437470499112626174013008696074775505736425328840807827594436429040742000214302636824060495744746210738170114263896239541104373164607458254877233347937593000080133091435317838898656343402774812994658248060304285352619986468698456009037749737639006503062525324050492623557561673708296291487038791056950114191431003745410404160974949820926245047373447132820391096390796207001896512668665260846119073316102928831601328018128225597091664893581751329041540326853415702042368403055158650030892450293355574262331302963688748510997595942907557539929524490661174288777822658325012949303981531390812115378853849525998470319040044666260927492402734173059685341521305254142037646444359547753242197164167581042623124862649716903937093474233291261735097506761411665686898470220196204731768374096920395195296081323291948615604329133643867547805306466958896744536309829493633017584983173829489755814848897267851075677643331102098856393050574418871796)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1116259766574156645925005290858644043211264,40891873363220765287727499201749513,2967430406040942752696154964602677319803402,112699894481118265230989727410856304832481284086915390269727244,2221526136619016140598567471888444362072589,297767761025215142292821146044284805661,4446990139331046305493632950814,35977479111486407688260523340526526425834043,32454083905769155516305810110489154,319035084756178731941202820753691288172,1377623209902819603802937617893691905811061,93181836387009038940700259336324666978373485732470,40242836255903469238386615511425667,291121621383012672350828344127736881797,38944762048520955705405753388933766,18198584218169183182351235154425293858516247175,1508699382626204477848403088846902719406072000389325448,1040427758363174798428078347176713147079854491648151862153842148312375852109210818028274941550727411218275062882977,8615837084598515163938792098,37212286064288032692953225855205248040280741,2497266305552106176286262426895249026196443083416233,2749643709685561103958167148714574402921131,1050648615683406520635800399819362669877636804935381909378523869980273752928007521198442739154584694170115643646637,1057562725047092685658707030696310478086230814359368003077886134600464576297944928455999869005829453231841660215984,8451637450077652281172533943,559878120757253355600389289494291131,4453598765664889211439053914544022594247,1040542800307507281707590006275944967062346478411399415493886433450382986232422521357150856909518246129237156274888,120895461284069685629302340061393573995897115976553756522187982170756920494656170920081123171524444839192142554,120491805527655433043258835583820406694316920538460139044410166535024822068464597593860799906177062718358528731,980154761518867142934814696039890040827093878742703272380894979389151683712098853736218931859290620948722474918621,128656660600580087624593357971095836203552691899899219844915982803242267507339603510590065955249110162492990186,570896480361783624690214555511235309,744729421650964429776969574162923956061916050965690398103136873448013406958,2497266305552110165917420495691206671010538782302961,5467052735244370857320381162226,8151539913789796376506344183,297767274564311812705121484557294510841,1071090330323869965518695384747573170527080307036433417774681285806878817164536492667133357076748865130118997189377,8139956759090802884378670865528438727617471232846895270355506800760651698985849451104114828853052884424673828634993414,1048517509090578806645529,29856964829951874786206165306417948,38944712494650724258046939850908452,29856974723800339790471362243765030,2521466896135075062695689343867439253848588708324137,8533844848983537252933608329,2439314165528827620513425747496708023002100,309093609858399803505889429941586963050260248775101943222387830592686000576566125182583896509506407073293713186857977,36150237397956239423709577694937452946711931255432478615563509889906254083976495273943477779551263275630583023532873505431144334730239]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 121741517671548064019766909503360467147269183897461994159108423455464995778929333322214616431165023261291159174223993361390636300266455005764450373453639887918668694440190877391262900513642546496195162705729069208427047684174006353591076465347908635584842336936049681894344782574867627235038409046483305366827203535899785450415499535392160031720271383059804864054524611919253045023814425473833581759180083299919973945782159757019176886621125149519116483329281528004532854214883910160733788652831485308372642908664369759700381949468289130101773420563016024279539661540996349974358825646494818780071922465393191137839272339763338057111275729970162596384665731083812153603796453062016544631354060719398734702767663632674672996477922714724092809390233087368865018575251213974743439114679388378758829271399458993405183530689217363303652442886514270181294518297792853455922610881433598659799291453058398008844802207131330955335668914107381990173666165943682067111246064174012659138923344703499935782177737130923698034975730294572284538327085361617831863650394558732934393608301824927694865063057964206197663935608683480677667580333926242819857826758085888807026587709856159842244285973356929719940142005735199475013321557016299015597028086463189242014664274851401247597335871731647947112939320947411255078596375282814713466161327748823110905292651677582397273527006978233588917293649180798973360502283293671001611877431757774673508395465091107447404082012980576023900968390774407413962383366038610285698736653466120304658047447223272962643615914839622230705403053718215407130885941886790413047435061389344956734736962531341075064042655458706182414087923304660898495561197053083454190712865357757039034046416782224688020487208564402467194353517787553010769422936557506968842820403463736864740119905946517362969914263602357976672736111309686396591633771947180967968725386493024399928520236788964892386412197975770770064773390378073588718844228280423838480373734350120137126495157307833625401278058068916197266832334412757075494457248438905292280063288864644865026163867545942071577851425515207280631901708674406581878824567700453180341689479501805841692823918396871160897069024010200554842198287942382516039780518667674302261481912985622795709699456282704564214827682659889726914228977069518627377682536036603488999370957416848208227186346585619839957912621429583683905153725321029438094123770614413346469289720756338392286816592960006848186672830353513188016196313833924379337526564618436131945555425762377771674440314583572017317025533890347705274490372055893167193067650421511788285194591420166254568553491920206034728377552659800422550363562968456677300671425115784442405279984832219450911033953129321087753784902631363068748260060473231493633525337333165733770868946602153949575822300449173687250659858871113177948463771304066260180487432201349203088510922486847080838091689013696511895068294155226580056595012697745807688746720867630870901042184265489662681983656918360204278260635692966702145512404255458561678636387430491230626510488649156095195012170646)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [528966688551307135570590763212448775,766338759793916995195297696270913834044454679795049497,2931567749430542671314674820122,1312278362847324381236884788419064779252891,4736724327756878534389499069343697642652,367550365178822037176870511019734181024,24309140885626566414948164072607541318466512033,2967419103951709033279363452596828615615650,1037271317131926766569798959326580947087234111193795899003933652183423895051958056561158438859497808754812509070592,8524180129313305570764841565338458418429574078697378338885851857743032814226104926951091576373715702312804625548420354,8690642723121028804251790612228292799222235669415083550246864247196345071419924749074024343867792288464520221969982723,294861819739838949280120990842162060450134336772,8580824120582029775240330723724611531696050252947067541650348935910568312745694743243568744356774287551192010336609541,671103149185890638200568361735399569948540094219699506201742682774560524677979779891879186822901665621118889402410246,980154761518867142467469750225708963431250203627079365352445819634732519014924576231350544189526550419841944233223,682184963428626585479021841763564961331218770889517913077103140294504633926213370376339449207088048145095753524684040,368943106131682348102526690450667842058631742654146187806703571069846462129582300611362867221008189964888183956340525862953788681,379096925812300566582428109582051205230396038584477547334915776565261335082972042883237773493362216740147184973044884646507160842,373681555315970850059814019378646744872121747421634155586535933634373402841164180338237823481440069126675717764135893295278695691,679722338041351930528254401757305985468401287185113822660356371956739276315494794713126057566157740917545339275289870,690804152284087877806707881785471376851079963854932229535716829476683385563728385197586319950344123441522203397563663,1071090330323869965051350438933392093131236631920809510746232126052460856740273366759390904232083980169148322915600,8663553843824311621937507627973670930406409957613893515835957297495138405565322272408298985813632716863192954545743121,69610099752657686901765394943480227870451543746561205647322279500105553870481851840299912085966731932984978020682948519186,980154761518867142467469750225830387649518047380018614216432649349600090761565537359240754330045772985345769579795,70980021319674951453303596675015273354187199379425098367748378725362591619011588620819183354598982584785796507836566578452,20743052159596560554625323324241398432693220875543672531758868331991736645025760349962775485497097569837526681355839288223201,1392043343244583914647239535834084712050745683404610288409020955388860659016564302182366449027201043884132130052115770401841544799730,20353708131298843752309570902501667116653783077360470476670826321022760213649136143999108050892488895829024828657124835512140477665224191]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 10892551033307565871273531768392565230298422191307834939400827342379089226785189954637935851220622533791327358887362168990255346112320754668870624721040198244608811808653517527961052583465168914185559750567081711550903316967325428481479916908721709173504610255048220665450494969869387912573782911767430129345709076219655731704044432208848825315076983884986242223376364933338112501116766521744468285541413349865490039885054197694479293796374218696218935994711352892231750385972549890653402611026463940749391523919201587977120238121999086559277421654598845247502753572008834773592982490839824326841600227309990953230153994578567036739519485995053331816320221625380378269633827788882312074752272818911421078405725320817273528537053566838455772251822702440423857408268530789030527762859683577513199047933006837770155633366144638018774601229388407761423669732722032926593741996778741710780756366031014231346552014498377984430591938998804623116042375161297743119504846936501148714305793803901484077237800175205188483259443590518078869363322734216100847576267230986889950545698228812195996768651414556844929274186376032374392430268136297429976394544169320587732128806873391452050235482850929207321325679879577572636146583694407756101620971462446227570008155157527053644826327484807919744105792393761716521434017703594528891691151443319180483192849722437549673338698136645033110498184824729790606337420796652938975866610392509150930588190803801069187371893261003415509101837068441834726409484978941632856008383038401368697734106148158434566269749479164339775604126198712026848382478166496859287810856100690016605814878217624756500170069349032532615959101631144260051965341999766958837295246090364207173983066971926747611359021563876624368907788886350112543483473367600661106155159242430529796941995153323378270665143027588515033749966277442301129780077380196284186753759214427260188773655087030296866146591889273820959824100298658758190064151131325343020884603937082822983060846537510092746098317646975027444280899181608133097998862389462027746605204152846537454046923527980817201179948013923079365620694600654490503751129923340957932260114677295605894860789984292226937524004574576111648505626812021016099036390736552047798429999043483764840446598805138305974682588766911985811715210501227228264917990467153862406928975947617006334496794808560643437938114980778965751533692797084058317385052223123805093219647844406641881557652464572226321946731187658907193010776231773574712545769606756388383843958588995292091012434665389008849335627770765450021199852872427589738498643838309062213795434501055095876046688074820465303941306152964585657737576809237676210720512284479257779741943325767051634000867506597031322239611981776536445651788101926372580284716364681952600641882135521477225761202140567170303591795017668577047003753904480225759895439149599240710464636024391701423913042530018760794651684728610397771897)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [570911811031785120832593610996786709,29856974723800044570451415052887851,3022383279438629878902982889136480624255626742109926532365982281056691333908146377709614228322060275468031759910253122459701889574724,4605853704487807219401026215198228380653912751711627868692532622328183739632987207284436887324298915979831109,4446990142873217510803502802759,127005341597067236136233566926478333606179165107698057435824918838883683036555894448779652597009819668173662024,127812653109895741308320575881624668209339555983885292391380550110347879888939041101220299127704583909840889673,69610100987427435220935952838653546438413379259600062561360534924528518148172997523043909356214153786637214834750482655063,35992595757355279197165471778961212500453209,309093609858368440517045822245692133336343661384459050288762407780302406485943373865709350946293072652903482931652444,2341312180540010392155246969108659447474014,1038482426398829167847263,300738741176666369423335599917139841088539961184,291121621600943313329644225852143150945,291119349317379750798204060474693232482,136262178536884356192017247419265722211,297767842471780715394705284837880637284,29856974733472189069246165207656293,1393934830928694497194470436540588578842470,1017130215942058372807386181152894240963079962523343597742171101317265015472564996302824086148553818970311700359017,126764632968600561514,2923821084786264716932543426334345320834925,29856964820279730287415812662142831,1354653332502007322667565234796413663066897655304634971501733747,528804429274476887568219798451103604,39149222196315193482619665715556694687540594727003380334180696840238476817874087890439583703564187025546158219222072112582001543980918,8533844848983805534306936696,71879657775652450860890700932141821723073903650320724491479565399731784595808399940365143546514139931321096326908857132923,8691662554417304413943954489118621705394753545542474178287636422136929614302848963722884926701892226250053858845894529,1071090330341788470469047798802599122121717925620143430788919754360124033597433580858157543775711742519238805530502,1071090330323869965051350438933392093131236631920809510746232126052459652467362215162264968197616018941659639293842,1071090330323869965051350438933392093131236631920809510746232138026544128204284152092151003248083122583987743205271,308777484752366908594428822798686477779825960856,2532110859325752014102489825577039316425294574064037977648682195944465314133386243883911442701751605002026807600651282331,35988370805683780147567827266219053303310236,20743052160828174173629053796972177852961178553224847501801992236656452072656454890681302780109422204821470052301844714203047,71879659007115891579734930148372286339812441318701027280446508878783977743038668007533379078340617331568123088074157696937,8774372136760224270454495306203835277537350127145858433768842434962748818277762513559131003973614246867962318307829675,70971833087706938807600796861618150050733558060150053918780963623816058804592578176928258506493442126609077201738215303084,1020286657173306404665645194664009412384841926909628916905431777334472779437605483881304919365662063618406125512625,2464382518668588766600331422186919136035037811681202,4671454717468771147471214629913951051942269997821460626862981791080808948631901792752747948486386172182419909160786319098737960885,528966688551307135570590763212449724,50141086573360433399421431219265019193606262548773483294540149053576900597373839298,51428221709610096115574530390951606243140754630656086194431945,8665784696443007611334029856670941503896279942932761143429674488645036513613237507692492507764867285066875214185473999,95279699800250469752930200741586999282316504528630112670497894870632824729194753550378323911757464468088184183876515324988169521191555540973,173312764309685861475587515524902750124828063861211708944005311293896211038943598591987930320647805883956269648855318870280480758,2414410741082662029201449783584794122461778932770807,6394112415855835946131522918079280955312833297514607043988689794850105045604401437169858740787587413483809382746323269775926269049211999450468296703]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 2938133375101389233442733251190065569614882387120261371626144681279941879613196351502288855932378296152142498622337534629056841517854050062765721313158241054912481718424207161693392625570798858836810838916771476066507087400768633580069359265970562467616681047639992503892532092251623004142552360638217976908684194049376123509717693896449402491137103323991695744547723251291027819784146891994275782052116344696727619938295241175585767245941508727928522311537165791062691613632294077826121109385918178777536323862771754468601379993839040497091749544838390930780843062001772426228072208253677449142880527240331666080897509498331802095215561993758488066401403763619746748865110623538363051793655400862109906488365315720402343606976429047149649049118809115694145323410719640298348545962514861885053483210308177690478633685654750285011514677677078130299252412807668591496168776222057595061880584864728912744857551592272316468126809722875248469678622367068788806322130528568972588666690001190500910444602272685951662820535792436926886148961068433797137546626899764518696259701396144742981213006617454204302482873138789546212603798971788734000532405930017921658177496183380225917395897876151832876470751242544929920085993255547451011308775353697571857537487994695521169320274405360467032267437496038051467043623748339565969468230509354330789358968459238710246054369325816461101789232954947439616831007672839196415196033048904398718826224380826832446512209163194370491030433027903800287780284385170307656932803140463752590033889717984621135033713717535200805103380682154723777484865288895675609545013141112712747912564184726695245635456302079672516602395124183203887523348590386205704702415150927153597389499784338000854167679040362721380293607087709636688932861803356003876860838288040735262552594847701757232110209583880675235923806311974545256622409302005422680126372566400143839768604763359132872126758889518778939858362099018786940577141977416289923043258097188027770048292589432431617423789573559729623955068672700205762902196380837984845729660039453270982213023756101385262490049303266259720248277942300386008911857077874518991374314769392400831326230471284475787097721354169747294560859825840041458107911881052317629382450387281008929571915856141886271203994721267265866190679266798762678751365653581246095128949691997196549793100075956816836048723071450095210475797463170990312678106531928140576403994691036780654425306813842212105999665709385143295754374834249461517660730554634225349638768865301288962321004150303048989634993035118615145670716813693166572254347551207700108532764670615706068332293002907427865217635724383006795646139941087676286501715558141824670068688987831031865083694269367077053270578569915709823225873150343774576118167186001486984916081849331065841192653880462991523571043520391720644418772041371127484052674605732033736009085990136118089808328857982531469912920914995667171567590428926682551901226189230786972405890823408860555501262233063436837701724342275707938)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [20908427133701589586433120747462219864913518100131688832510689631447342249006796182579023561578444343000061561361631400798230,173312598803578183030954441606452021067706035808562687388623458024097134657977465723208720254766272388080218239320517009595279399,2439314167963033696482015632252418683578424,309096015041242321256354727326029759657538474073551735962771909493185286711533476277344790543678274396836661125294142,81320544275502152844727529776160463549057826433194268455916243596789774860843333414257525459481840259632986171456,1071212344503995058148310361843148269636063411327513511300456986644779243509862158188829443888831241098109225379905,84326678745616196021306271386748505538865912058294015472196521031684581076730810124603884937376961936495143397442,528966688551307135570590763212449859,2532094851959754291594763933261975434897999527226300914770555067006438806906208660656539205678924129402824161530422077510,3733781917667456045622029199448,1071090330323869965051350438933392093131236631920809510746232126052460187717917410840696658160535800718303143503972,2967430405716394486055687212578685037160550,2439314165528827616885910400875477365434476,8358188295563726067021332590057410189629321742958268198338660065828380375250685258027152605734046277801885952314026137,8359164087264713820669660704733508970266455896648764843212607193385381993012925205104313280955060493203408316677597338,309095563882538087659195621418426121216921871562189743485705439645595813596984626098496367855982280029329163733280923,81921771140855790795947443255636224422833213128211895924592255076835599035013451078497057163030958784590441982108,68258453331946227220795731708896715217551667542223228460868766403355760248438812091765460447060631674820086174550973327517,83124224943235993408626857321192364980849562593252955698394388054260090055872130601550471050203960360542792689822,8579824580436797486476367802646226945121615165347684202706412186105368223914234902989030156847029424197343913575557279,83274531668533518735211784079386882550601606276383088170119654676438151433479465541932147786100585557536836528288,379096677815422200256851009759423384572782493542669446529481065831759403690101293846538926190705045918884409703031763756833155233,8415808078533438025145149863119662083532932070898454045977104271552917491532515021396790448938119078441795701465786530,81320544239665689489607736222858154143825038395691366037691188588123353524584111316970350219444457996614266628259,82522998042045892102287150288414294701841387860732425811493321565547844545442790840023764106617459572566617335972,81921771140855790795947443255636224422833213128211895924592255076835599035013451078497057163030958784590441982117,68942213587457369689065791185451799892611381699525264644321413374995556968667395401660582803985749297225097504345750087847,2047259024915835941527102356314425593604269,2967432401262328458466435182585465026750643,30506001939687760614737651921856693,1071090330323869965051395257704489393364926329223945248873152333363125709396104601304339578148439898058235272341694,8774372888293900033012936417456443261346117326877867121388204935878076787268511230990887358932821777311398924770191562,11107018054346282472654402926087739025891895511,199141017445507029897238936951423518152067944720629,588840123446296305795713843673464276353928925338743413511946758361548416495148294781366024051273979068991819088741518545103286,1071090330323869965051350438933392093131236631920809510746232126052459652467362215324563876033490945151792519948736,4565703445800262724647241468420632999607231161985189150792864258948571008931698544633738619058152237820148377824927866813214206404,69610099755814238225431952737473037982054898883963584517015331344708400257217052017243925331265584447954442288640009808334,8497326629963096545625658562436551253717229461250147173745395446790228743955162618271381536875864132074405036220852696,69610103450203569577107657438604014184639848336722217552372687178699391243195416657736798860794571133696582242242207525345,69610107143991307067814702422034911041774800159804677730338353134628651467632341167226941324743426672963948608858552904163,65442658104313403775354595813862,1037271317167763229924861711893292207172055651140836788628611960649260136443493554241721565762018093141751798802920,1327940684974769571446719932343284897372572927601888737406855657,8497326630330056324184070004294282596965563371777597572012320426639127695388610992622907250066541747396630835435252207,334986145461851587815856669872042453489,1393932837086700819820661080829998158326258,297767842154857184562405385863562275315,536106255190535403727764223521040885,2439314162932590055935668003170852045597175,4333295112612308054594315580825606924792,8774372437392076608854361590377476359840385903161746494195130478367180763777675719578516452689064997615675491345345017,129500668091264433940866140060567004197765827815913147298451415496136655125740165919959832782793636415145093627,16718682701465281754507878150972011634542398058793630111968508574429725773840028918166474417148226827129207916937372461642531644433869311]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 5572915342055782367412755711057749767279577496768897700281037265637182878536557159338960887338000315380729050630607873316424462343623141524340231065678245521608185373621770646261573718703109889967847286885005498727992908006288270485962299446231574583965423680990387241167303402607100968579225011528412987384439159105865155061317746649183495326081763360904119941201220890848413582997535865562174358576555154483858177707747361911228124279224422117430641974631584613625978572501418565171408362616034610806832360733216330400935975809983250004725908834420389337843504672752754812399562454318096332009726569812516936712326744563041238184471629889294213197670616955698142208858125980200580215893180102218687163373982902215162640229109686016365659166122139419123741502639499971807635429719429516884762114830744625162630928455397572925100188108208431226636994691904838037206214839929871334924285834028479567669502394583992626474143573566533524939974406644881767941049619073086329086265677963429874680441539233655665341703607495842017078554780962730992722666940261775715024840389207308915276395988651116937478630827122007050344502001621939118510621860610534173465246252781135283141736021050731155188627890207117865800044390976019699810905101058347528540001098176705100327959472338897891243661919776820090699414198878442844855557150687407529634484320032121437426541430113833134449733295915635787853950586731543723812760149589734844267289233402401939041943069864286295469936754078621402551676271070839597013264519780156082630758224443204530687213048425409090548193448139173130956368909398726581481885662059845982539365961138342037996744307771811734623214780822545486227785613581441113070616532424407148791391237873773541915169542438411969676183636932731376026575504762328863893559554542443367026452111486934908113693949768178982790762704505221913271098893804690035713698668419071572782292382146338640577017358734580603092272081472952034051176107529191966170157142718505374695186237384069275618668617103712429731447476165221970724609137598168356613018719929713252443984687337270776412386093786546606908606504677808463693496773028939378483695725420107764526105638086475484119367818550021492646176142190045508413954674577909301217796881966744145956575565179203592642089435770798760637536963128127706483466931715498100429944884588605823930926210840453292741474850719686100161618474665549846235840198593750016340313275584817811837717894785795168502846162391619972541564995032554119185134696414948498269461650969646880602369072279470661407984370091137180216307725158164503639164535737173966847413216438097626710613234549976651547401306864573196383741352370269991933726728889553502267792997664740778141883669748174728792699255471534005856456331864260685601816644066499117975007273438090368596048637410511231200015622536709630854451526573536097037855950881530575910022056399119629490738740092768276205415206603480095565943215603415712605908460759135691670695742582751738245709949082689484703343367860937771852637414544557424294803157216916468281778277135118017651787053522120698359238496004)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1392042666323271873430569547907344408646762985314725494233993275022147231876681664080250731664819231669919993250369171235806975732226,38803245693227757678422257218138090881067849,37731538859416561018262697686807280068527845203859442383205133420185983946028331842687822266782216984237738929106,36195386763324221282588781754657502523967992923538292830354443503092023294591675955226675911110570577908743618020239044881364,36195346386118070546886560431238908027845101602809582174581126702077000627853977632996922401574393729131413126663968609381342,82973918217938468082041930563058555813979572943589056411257356397914603891985175021207913452111675922461411617778,37104348807324399383134343099557099869925211674997673246498291255016857859437978612645778682514340398232539562140714229935102,2510022014854166951219248441347663637412579547335784270282881623727854440045169984600599639308947128006760636970205482490105367668404405775359]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 575838129750524101688132461009128615412416900480703025547142434935461456215399809401497488339127228033174496354581100428208533362754543157693759106009695355459306937035224180888837195410536024436978334302768239977827171109181237322912409947597554817502613233773691075960967445320904590412171034250573365065324109543047503902350011495987828300662900871688605577628432092764402466382565028454472879753543771919890275763148523544843962173748063536782597597267433353129419083668597218842978156050570129848094814914024636610567438837346004265071730049742937426758292949079097528240833591147679506266171948854514361855313973022091515615414379697885152875656342313124448653509134302581584108734207138489730152445517732475358920025669015831284043655603414199785289876770162560650598961971229468634850408379659098323538880352438230869475434922398190184786695540798672229362734928163275477364226034646767085041162641581757047424215439128905723721617613458468169594217766527913199184812987135960448677921004993937441942157074686886007595915247854295100783895017665689462572681523966574894483205962882656058585854977874044240813525200379230101450071959702906460990127907887703923386693023868924176154334123545853390300790045425336760715333498084192616833665561799138201798829275312712782924290754860585776499266328038860073581824136039870747626114361383723071846441722181499300424687117054429051687018261461835831973026365939194747990619854605821264172243474459218124930680844058908175370815794150451483585910324673524173425109170408721918632268737929543003111301292339087204861213788186422046569886247934335306200183516124597564139822552532350618361400203469579074414397835665556901590705708779801455982743882337881116052596185709332431204103796259869398793058874998407609278257105431306558310407013499191048267159332310956669699568399141154422752723470272262759934818108001807129619470273353865325117628950641823662734880254894100336507728223649093634713916731585712998316931726714670272847012259520070581242966536984544139888603743973409465953622741195419846621941404700050495901984094018782449970973437498974600541910321781300638304252113431017511949088678210883924014397149190423848129345784829676183814075929900205605558864448092488995772709073811097039678773713352259837518914146422554287119144673793973760396147096694343088296483934805379994071837667730707484700993982092258711930069375175334512631071251458261687389831101255020684419285729767543040950714764703951039583010376925197971457571085799835532015207111304196846400915795893200545744418325404071181606426637037551047704119581606557800291379364496178056094397448653988865188089294801058339687659664356771724848403442954366875633913466793593532414242474396764335732385661796071246425695791725400498399935564557389443471613676499197809158727030497222694500175468)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [69691372300930018442830211558625,8747283107138433801686965164929568647041537967774612749312117412922311492876546422439066501620967930992997881748761826,2532120709827301112722292895308545351215357941146921484855749480533370435860135507500289642380368044782792080164539968739,1071090330323869965051374887344726048504063644767061155091541818679189050033598239899846034335442264691173438368996,8589247504806682855256206565,8747283257500203065996053466134986543046357806397413439184627909687543922997192980063126392708540053665429896751590630,2542211320508136983410407042959911657708247420814942056756749207692170445039568335439424757129841591043371505738877873383,69691377136633296910143003405544,69691375925493147428529279970537,38313243082525698025324901408893797280099562,38313243082525698008399644209923057177963755,309093609858368442157750904953160717065741434804860036506130715431121841764029107342712035815621984393689564545395949,8774372888293882115054998995022758801807872779323642148224227058681797587355703520655917917645258730291452751913266414,2562386379444690082239590019175224661402533805119231403118207519405412008788389328996871235697430489997215457105034718447,316485093675216655239190298851758810548965637062601568186132265602419634712072988287477404558885780242253273056259312,8774372287066949567979821891130593472054919879189541563901314135709442342484918387160518951245403205593333357414034674,312791306084509859617571444697994212896476118813403761826946328261400883508326562214676483419827700274934700650376435,4605853704487807162360039684857310851459855755932018910180955624723452736287930522355237174567181749212786131,570911791224741243513593725497486805,309094812348911600032362415398987386214874222107280622347172928044326669425243872299468697576132899047797608325164504,751372982982998053601641094857114965804516529821199837,10147000115141112476639020669046399798712585779595797619147292294441188654095416507996067278942695686842461662,67552369383311782498846214318846425058718357038381453265360804515574187143347246773338366979199194791248960673443966201334,309096014802713980234975094813052942355432238456745663406344054791056440872475345233240580073571678061709355758235130,20743142965216634494796320286058551908601236470618574979058265501289783042318146620585991870457428114512011803347507180842495]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 3026067500728119279629889272439852680311785509345143816595649030681259217085911526320432358947618510549416420768930208362824865494547267170919204976557230881244836954367113051284364194439202658822411752219744825866538319941701179959182502717207662318116304503944354368934973419233233260886153544538253487492583477653021394810398368779177597799562159771496556376548072845080107649189209764349678420497804219553409416064295451746294839480027403305905371293608958480722560134236346174725201330803249023850651893101098265037821581245243473621369698902430304518819902941735919178984198325307519121459073272544093925315016361900538003523501211993150166318194370434545298718007751707454638515294154231470015031871218767961875109928942745076389437216667793060391413809609522003974197390604056371140758883266598082635976191585473523439628183524218756469533821833707471052797260564598942191699460483041639016273112799163452509169809752947779648387224277149407989915165578680221637798392080610659841790882968628163444458190679226517184382037260108793545961696721777739712707299810015183249699254624340026461939158420384473955804362234634257632582488072807772061188861304985652752051180647420717376444848769005974082571697259910150023364012805039894024244210138808295468949128295580759256325572272141809141235768168170431774327878888148856436198195708070849840507918916598334366799843708583914282264631118668703856666230035240836991678211675115471977342581774901658044492717990948892096695573055097338982819795056162116189167900235614591067906171545447603855147739986310264351292575910420448884984257349662975981783040037703700099283141748985367997241150910545252362874427810857961344635450054164041663309657491452960206125198295709967707989239672439287869619234345405656946199830499210961728058711382741706538795390434962497475691336164444847833860617799309740127962133585479837061503989139330193937708583764010425811375532999065089400661113323411868646932436340261234578303698762024121071908734161187444376502162741693762000405536548353694866725280534396414170848875624075485915618267260022577447410974687402030589361226186341147694780337251684769947628763839057815348299888028387074867200155277306219515511805325570798359986985560413579537802622888662556460990102304493320675880881081210732304102680573709249148198298789791059586560352907502622474920859986336505947809662633224039023969804306071432372877997314069301775286926377086104420380114571734824476287970481682356283860838642811130984830091123422896035939512059804709173766487767628692348473355071632116867340535895144991157165917205757658268730341939670694363026201422122438677218575534886231473162188647896143988676654571506889363733680387703180615413955856216593052491782721247378993659394157048244787501987334915642323065501439858698334510440010997368930162378215198143585029103928385542794071049544524263736076)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [36348613544293647046386061483716235,993231446619751845880358378188631991999678004059400890392544015764223858866762716044556427466087860246098806419091,297767599320549958674641280493946941077,130748331338363032843182426627611339493559159170020692229764663824763141170332301655549922875685544788630810415,5449914949593446020860059475467725743961220681779157877732710351376770603866199621068669282173158280778592048,40891843652658051479112226904387386,68034172191032973443724263599114775024845371343764131633713706763575365476214054586310630055491912726243888392909409595195,2439314167963033696482015614238020174098238,8497327081323677926893024589673341575273418986416286322311119040368578032571835957467009893084405434516253888288501570,1037271317149845271987439278208832668927508096915863624650734764370060223635783219272280278198971073195578941878083,8581055893497394592510162964507087776301357817727336646181710550123149854153042565172162565858172193133344919914655569,70296009876374178529815910443016342910565728402633116994102193183654861448116680820910460145697422797361259101641626464093,271182389694265044307278292403639562078,8663553843824311621937507627973670930406409957613893515835957297474186318092546448172930960051812083493405505609641823,4605853704487807186808450593846451000358781737161577291869038323673203729454740017614336091110911617045475293,1037271317134167058792194648734930572963528986969012106170092217625760299929036676174019151581304930742677692067806,8139014636096281776402663274127532254324179692959016184512467345478297074850926899383875244117675624567036734917947359,169926009055267282424221825867583986300855920995970630640055750990792293857993146265063546504162369308108285793698059268432965600,169926009055267282424221825867583986300855920995970630640055750987500481249796696468215823345773159228784038830192817425308823521,169926009055267282424221825867583986300855920995970630640055858843744605857166232260639190007230456701019831926814594917944373218,169926009055267282424221825867583986300855920995970626116374990632542439948809388484596636276701189611266141338880874803829518307,309093609858368440517045793726691019948440809450349890748528195128276554100627074419907705794653155737284472173866980,309093609858368440517045793726691019948440809450349890751942938472326908436137406989207053283525058222298480062345189,1013490819000004036942991537836752389845391257011480319523160663983417795050511764675058807034248489727275934265318,8664785156664732860836255924719892955637152263677075720351100673607172012917474137721417881649802638870059004394057703,1067908091873943698161246605736002971772110036961358812012363747453519146174589973771903735879291270580987232366568,8248601465830003921711847761804523121533569495970697182275522202216203734489168765203131561652027278229430414056992745,8139963673200166570543226427213501494348283983181203632542177713865517470644522214233867517602487920030894449169117162,8414828679471043130889250708580856748234423245872833471938161075662278182161064820864405868639594543376078688382726123,37731153547164116274053441617027712396049903497357164398430534481485218314958179482982550705294005708319809974252,5648980702977209776866864620951375210738539692066526865165105968369915875242063712389528274883835855210915647950763962350,1013791469146576943437305577126275749818286397122780411159109177029195347996492451971579089626338589883275006816239,993532060070346896533528231705021027139182091425661155335994549008581185894888537522445708509425378520221702270960,8664785307026502125145344225925310851641972102299876410223611170372404443038120695345477772737374761542491019396886513,8664786058560159969745847914744234375912494754477660124678995867651239173678726903642921989623860058665459317815226354,3111105323556317703075468673658192302756980065621068250496767403271225464556660931972301263477498206224385280537000957342349567045620,10000216203717747899895928131747066234501605620289027627228086608720425590025753480279586091543647642902966261,20742921027254306936550515852976560827741201293453445791769869059560075858595683832114389732676773569086922368823420556259318,8664786058560128612771977199451944874199026724752486573442853014435969562751792293184421989401323101082712097006137335,1006909358621826650599631531955430391080803676527378683446463485693093501157772581761363611920580938941778553319416,8139014636096281776402663274127532254324179692959016184512467345478287209447238745500219645444331427175284611303452665,2532094851959754264715639142209052835417627111017266332003157844184579572583149958893357009108891282323158422709927522298,10293784026564477053382113206345733362923565938902567611066497980161951718165079535712548466341743730781958139,570245937188548575606727907071584703497831073297597959502536257631116359741691639912831231920069893379913907081926301540528124,8304010537043683658104081754547878344329001277178249455550903412322860409093901912030292000648694270868623805978357758,309093609858368443798188956697018303557880575771054280055948312740338601664747230011236132367878779569330823576530943]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 148344993548647839290596307515871663472166031165973110306626239842503533052402631520821340166749957425529890268787586004479410269072649713271239645285542365052616378248244219736841747730173136964859510245283436871109597564011653367630894738222220396698931926723704714026430081614934473554800148368626319482041113668486783468317332259008242491404253375721757627253058597884331263751906792772596298514085782098056139741160140865945676332523927823179206551885406913804060356624476148565470948932097141314201039265644334991684875612933578115993231567779056246949511701403326531751365338695625802085675162354381406143416119267381399431666232870800175421826776637585161224429530134479628060244777882684348531197856295552582955408684135855904215104754066418583939321761099841891122797822224676317852046941812397694814571405547122228038740525786550251984899708147836033175723989768078888986463491172231836137759736059761392907809620461584020488102622501244555713134601669480218642302214381290301823514475266021380206526665180333471909868008214491443405172861714968184109252616859505735842665643418344041958076265460186208886411417648121182280525743525681769098227620959950299360876348685507763276089359251609034839933495879457637553471369136273571581375441649241618328958964709918562982548692722603112257417634123712520163345065237909616798821146184682434510638299288309145524528337962314643678374277420236157481328372994797262159458597739626646498904898921926714359984024910823501794318186897563061347507611190391556214555420320514620328462272627249819131145672148513417326203704249885482604698715785419290063648213128745611938949997836808994363716226495564074545885870870535185536832866559063183023717145477609796687288250370941358423331663381395189925805184222480647679682081006661338598452536463177362497253113609612154858213362422855411590184650980256853888829220328442253974476514094180794888286819386419259566353872074837919665121468937798115901060653603494272439903994811848060214092564007518998957618710987590786223955272607897562421747232948174126959327016064411995962114035601491518028806459740449407416392471964268986775605247008182545168551552612542252116258458579331372208523429538276154917968611443761005117849818444050492591431085826104513260629092426086747694444050082681821581483657958277855817290514218648521727892704411351035797540468526382803192217119583582997562270556973668684414776535557895399048598294244533550803647764413204178851022474218102291602509878943849170471546065325954209309079749528581996570642010229614018399811175353446953844030850745164683308240647083252455317073460261917369826390925165015105183602006756750595088387944887899330721861338388543874537018521949018155830483150047221216532466060446286355430693513608710984392971671739744680524778891611715193891072811066098138785189363546924855157037138437709832184710966803003691711059935906553819471671024155745345670387004412834269477682461459961169655996131961251419325417617663411013215075010198095226856704370673214574658275185579312576273981530350124425851837)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [562238001036109272749028229967172628582267515321927732199268993441850279959717094305199983499649524806107]
def s17 := Replay.carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 476 s16 12288 (Replay.Compact.unpack 476 12288 336066432089952348219246261882112625371474135818668156544942930066752200960335879592980699967341195001059281086254584952743549267084470251182341258362599138240519844255344782696002948748711150100638276620793876171916293004934266280903487976330446307914271610035338462483415334257170269565561653041291476292357556450405809106339234555871085034010893356626798482424378666381827000168474759343704620380461681795094603990668395484342066151517198428846567939777771530409712968252872356218043543016532357849871525328333528655255653346841419752874478783722525101188205720093911184220467543867728872627899348517856800291424380102728066571658363178407027173281021768315834387919256730240802113796702746851652467931166656820676733618879588402611445281245714061615415247031804057094336486964180023164718689742009472062381350877098367096813552842532240786432730211787835295496648437052081455309628483203734659723131546440786592732993017577765304897009925463607062982398990813249245902162624504674026094662612760768416930547122073640877005309893858861749652183725783469448375864890233702987096954453073609168506308014569697698127686910659899170615861770084007684193062340645716727644270534576822843013106618920699850766900321710100656846343761558723389426844488651858415689659614396680565265629021933536903548654146102996539351153433664164706347932487614403445304159394555561146555859071182216545884587804287483076304316187930526937005660248363466339670734010551906836139396829820690930007800897924564539667229203672608859346154595771220770240567506017504969373570823032049027324198080771484052874562823608294921840109895624897112593171086626674305904011161920155703682472072039536095890428230855201197113667083722842297556265086085663841193151832206148516231839810982491935285800972084970301580749093489897963946570434056448021903895163702611598191925144479393483830693205549606015057509621824020355190284363274536836444120683276831929841904946697646826283379693560035496692244674795020314764614247954514270378305941924331162278821540867485756324305052135968183104934137828710044215989964368496005096491003624691914283754454643647000548799702814721447187426606541029847552963635380574411255709972645361954391219204451034794627141193708385232620634881688222936748463666453923697015173787832796089317770057930168392627193100187574107127389263006365745189841242083217159565915739083692779997914003778966980357371559747062502307523490375849974682452771023066728939587095058963802104992142842949472723977633856084114816061904913466156614252322336452171009798105898015968818280849683563075139072736058124705325982818007105409281602909061025602551836519508156580874636105488924468246458194559539077337750699460339420593672787415655911162898974974443616422821398680220092719366482325087437900550666191281510)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503058265649200513484479732133461853693223228936060788642081382548374152 := by
  have h := step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))) 12763
  rw [show get s17 12763 = 3618503058265649200513484479732133461853693223228936060788642081382548374152 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503058265649200513484479732133461853693223228936060788642081382548374152)
    (b1 : f 1 = true)
    (b3 : f 3 = true)
    (b4 : f 4 = true)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b26 : f 26 = true)
    (b29 : f 29 = false)
    (b32 : f 32 = false)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b67 : f 67 = false)
    (b69 : f 69 = false)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503058265649200513484479732133461853693223228936060788642081382548374152 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503058265649200513484479732133461853693223228936060788642081382548374152 : Nat).testBit z.val → z.val=3 ∨ z.val=7 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=53 ∨ z.val=58 ∨ z.val=64 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=131 ∨ z.val=134 ∨ z.val=138 ∨ z.val=146 ∨ z.val=153 ∨ z.val=155 ∨ z.val=156 ∨ z.val=173 ∨ z.val=181 ∨ z.val=205 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b3,b4,b12,b13,b20,b22,b26,b29,b32,b49,b51,b61,b65,b67,b69,b73,b76,b77,b78,b86,b90,b102,b112,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
    exact Bool.eq_false_iff.mpr (fun a => j13.mp (eq.mp a))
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
  exact block27 (plus l z d) result b1 b3 b4 b12 b13 b20 b22 b26 b29 b32 b49 b51 b61 b65 b67 b69 b73 b76 b77 b78 b86 b90 b102 b112 b113 b125
