import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1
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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 841863304062557165278745624596)) (.fork (leaf 4588025) (leaf 4211067))) (.fork (.fork (leaf 4522433) (leaf 4309349)) (.fork (leaf 46734412128261) (leaf 4440547)))) (.fork (.fork (.fork (leaf 4489617) (leaf 101716973625397)) (.fork (leaf 39729766433) (leaf 4243765))) (.fork (.fork (leaf 138003676356763) (leaf 466329117457)) (.fork (leaf 70926889590849) (leaf 16084282273381965851))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(incC true 23 47 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 56007327)) (.fork (leaf 136902151184565) (leaf 871577492225609516479488327712))) (.fork (.fork (leaf 44562194537) (leaf 68723570810925)) (.fork (leaf 56628540203047) (leaf 4211063)))) (.fork (.fork (.fork (leaf 57842559) (leaf 130303738880045)) (.fork (leaf 141304224768221) (leaf 25841409253391))) (.fork (.fork (leaf 62129454243881) (leaf 52615184480)) (.fork (leaf 131407143526599) (leaf 42548682827))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(monoC true 18 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (missingC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (bothC h 36 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 68727329300533)) (.fork (leaf 470490374939) (leaf 97318524526761))) (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 4210995)) (.fork (leaf 136903762043033) (leaf 107211444477955)))) (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 69826572574799)) (.fork (leaf 140200551768223) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 54516201) (leaf 931005867666333557036501762136)) (.fork (leaf 72018749857795) (leaf 4391253))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 138005018271867) (leaf 130303738617901)) (.fork (leaf 68727732019293) (leaf 125908377247941))) (.fork (.fork (leaf 65427854876711) (leaf 51004375112)) (.fork (leaf 1198399711211152762293703704676) (leaf 41206341687)))) (.fork (.fork (.fork (leaf 4292977) (leaf 112706183602189)) (.fork (leaf 105014166282395) (leaf 57236277))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 59930162339885)) (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 56318661) (leaf 689)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (missingC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bothC h 26 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(monoC true 25 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),⟨(monoC true 20 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 475457037097)) (.fork (leaf 4588029) (leaf 66528037642281))) (.fork (.fork (leaf 54225993848) (leaf 55794309)) (.fork (leaf 4407735) (leaf 43219853397)))) (.fork (.fork (.fork (leaf 772530199529286403885239697432) (leaf 440421933773)) (.fork (leaf 66528440279127) (leaf 138005018599635))) (.fork (.fork (leaf 472101184289) (leaf 1074605100974805312646807699506)) (.fork (leaf 68725987057693) (leaf 38118957065))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(monoC true 17 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 41 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20, 12, 60, 92] (by decide)) (by decide +kernel)),(incC true 6 13 3 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (bothC h 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 120409073868827)) (.fork (leaf 56728311) (leaf 46732801187861))) (.fork (.fork (leaf 4399639) (leaf 125909316427875)) (.fork (leaf 54860307) (leaf 95119231787051)))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 58384713)) (.fork (leaf 4440491) (leaf 139105066770555))) (.fork (.fork (leaf 4407763) (leaf 4391291)) (.fork (leaf 57731273482311) (leaf 452503003883))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 35 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(incC true 14 28 5 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 69825498701911)) (.fork (leaf 601) (leaf 109412615250051))) (.fork (.fork (leaf 911196409186092210184163819568) (leaf 467537224469)) (.fork (leaf 70926621089857) (leaf 119310502125765)))) (.fork (.fork (.fork (leaf 67627146567755) (leaf 460020114175)) (.fork (leaf 69823350956079) (leaf 475054334761))) (.fork (.fork (leaf 4506029) (leaf 96211495673899)) (.fork (leaf 4538837) (leaf 69827243663423))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(incC true 24 49 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),(incC true 19 38 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(incC true 29 59 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 113812943986823) (leaf 62129454227529)) (.fork (leaf 455724622579) (leaf 1084509830362490931464203583542))) (.fork (.fork (leaf 42817151055) (leaf 35737953542185)) (.fork (leaf 1138971334737397541162416439372) (leaf 106113677910161)))) (.fork (.fork (.fork (leaf 470893077275) (leaf 67626072629275)) (.fork (leaf 99509627953203) (leaf 136903762026649))) (.fork (.fork (leaf 107213323526147) (leaf 4292893)) (.fork (leaf 4243787) (.fork (leaf 102815008776219) (leaf 56679153)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(monoC true 22 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 28039358603267) (leaf 141304358510783)) (.fork (leaf 129207850852451) (leaf 4227393))) (.fork (.fork (leaf 4563499) (leaf 54696447)) (.fork (leaf 4260137) (leaf 4358521)))) (.fork (.fork (.fork (leaf 58384681) (leaf 4374829)) (.fork (leaf 1158785629363652716748094996564) (leaf 4325757))) (.fork (.fork (leaf 4276583) (leaf 51809779796)) (.fork (leaf 56630687899719) (leaf 4588005))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 53, 113, 117] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 11 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 2 (by decide)) (by decide +kernel)),(carry (missingC h 41 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 55450203) (leaf 42334217805837)) (.fork (leaf 42145980485) (leaf 767577832769376733023948816406))) (.fork (.fork (leaf 110511187370119) (leaf 114912723574861)) (.fork (leaf 67627952005219) (leaf 57285435)))) (.fork (.fork (.fork (leaf 4407727) (leaf 62125695672337)) (.fork (leaf 119311441764505) (leaf 4325659))) (.fork (.fork (leaf 4456857) (leaf 56367819)) (.fork (leaf 106115691307167) (leaf 124801751244899))))) :=
  ⟨⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(monoC true 25 9 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(monoC true 20 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 62127843418129) (leaf 100616656707719)) (.fork (leaf 476933612333) (leaf 70927023808577))) (.fork (.fork (leaf 128108608430249) (leaf 106115288719541)) (.fork (leaf 43756789853) (leaf 4407775)))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 53926305)) (.fork (leaf 99513654485029) (leaf 48453926946))) (.fork (.fork (leaf 55530505183301) (leaf 129207851573347)) (.fork (leaf 990414902064831194602836918288) (leaf 450892194535))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel))⟩,⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(monoC true 7 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (missingC h 16 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 13 26 4 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4374827) (leaf 4342099)) (.fork (leaf 1049843277505555235159850156072) (leaf 58384741))) (.fork (.fork (leaf 4571561) (leaf 841863304062557166928214507540)) (.fork (leaf 139105067229307) (leaf 95111044505613)))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4292987)) (.fork (leaf 49796268086) (leaf 4506083))) (.fork (.fork (leaf 4538769) (leaf 4227337)) (.fork (leaf 134702591025205) (.fork (leaf 40132468775) (leaf 138003407790235)))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 49 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 112706183635021)) (.fork (leaf 57056031) (leaf 1163737993836125587323841855574))) (.fork (.fork (leaf 70926889525313) (leaf 15940131898786537499)) (.fork (leaf 136901614280873) (leaf 871577491081897872010833952800)))) (.fork (.fork (.fork (leaf 4440533) (leaf 69827243728991)) (.fork (leaf 66527500754985) (leaf 55614063))) (.fork (.fork (leaf 42682916941) (leaf 31339772813353)) (.fork (leaf 53565813) (leaf 4227361))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(monoC true 16 6 (by decide))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 921101138278652443468940214356) (leaf 88521357598865)) (.fork (leaf 57465681) (leaf 67626206978075))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 1129066605497276867736515969096)) (.fork (leaf 16480603444543774819) (leaf 130307497500845)))) (.fork (.fork (.fork (leaf 56548065) (leaf 792339658304644129070137147440)) (.fork (leaf 54663675) (leaf 732911281978543932467369525284))) (.fork (.fork (leaf 4276601) (leaf 130303739125805)) (.fork (leaf 1252872095844639916863203786938) (leaf 4292909))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 21 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 51407077454)) (.fork (leaf 4473317) (leaf 453979579121))) (.fork (.fork (leaf 623) (leaf 92918464454791)) (.fork (leaf 53330676293661) (leaf 4358513)))) (.fork (.fork (.fork (leaf 105014032031895) (leaf 1064685864255900868649226977326)) (.fork (leaf 62125695672361) (leaf 4210971))) (.fork (.fork (leaf 4227437) (leaf 4473321)) (.fork (leaf 1010214688548219814063071363096) (leaf 461496689413))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (missingC h 38 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(incC true 15 31 5 (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(incC true 20 41 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 106115691372719) (leaf 42686259806)) (.fork (leaf 70927023349823) (leaf 113811198697607))) (.fork (.fork (leaf 444985893593) (leaf 100617059377319)) (.fork (leaf 58203051) (leaf 141304358985951)))) (.fork (.fork (.fork (leaf 457201197817) (leaf 668530540958528860065840054278)) (.fork (leaf 4522423) (leaf 647))) (.fork (.fork (leaf 55528894341157) (leaf 69826975162455)) (.fork (leaf 136905641205941) (.fork (leaf 106113677861009) (leaf 57662313)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(monoC true 27 10 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 68725718556701) (leaf 575)) (.fork (leaf 4530727) (leaf 464852542219))) (.fork (.fork (leaf 48051224604) (leaf 990414902064898750246514917392)) (.fork (leaf 4292907) (leaf 137997233119323)))) (.fork (.fork (.fork (leaf 4243795) (leaf 1247920940039705221736103870584)) (.fork (leaf 1049843277800734667185862017064) (leaf 58384725))) (.fork (.fork (leaf 4276565) (leaf 140204578660475)) (.fork (leaf 70926889607261) (leaf 117111747322053))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(incC true 22 44 9 (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 41 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 61029808365639) (leaf 50601672770)) (.fork (leaf 14844279480323) (leaf 1079557465668652625655670014100))) (.fork (.fork (leaf 4972718) (leaf 65424633258023)) (.fork (leaf 911196409186092210184164016208) (leaf 112707257344069)))) (.fork (.fork (.fork (leaf 57105189) (leaf 35737416622125)) (.fork (leaf 4407767) (leaf 68727060930605))) (.fork (.fork (leaf 15940171481205268579) (leaf 1208302022488926717672722595944)) (.fork (leaf 56187573) (leaf 138001260109979))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(carry (missingC h 32 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4325729) (leaf 45636067449)) (.fork (leaf 69823216672815) (leaf 113809185431687))) (.fork (.fork (leaf 58022805) (leaf 4235779)) (.fork (leaf 4211071) (leaf 127007083520135)))) (.fork (.fork (.fork (leaf 66527500738601) (leaf 53823291506)) (.fork (leaf 53332690018337) (leaf 641))) (.fork (.fork (leaf 128106594902153) (leaf 69827109511271)) (.fork (leaf 57613155) (leaf 53332555767837))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 59 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (missingC h 56 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 16] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4522497) (leaf 4432411)) (.fork (leaf 4374813) (leaf 4456905))) (.fork (.fork (leaf 16228415060087103611) (leaf 4342091)) (.fork (leaf 464449839883) (leaf 4325697)))) (.fork (.fork (.fork (leaf 129207986053219) (leaf 448207512287)) (.fork (leaf 137997098901619) (leaf 58384693))) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 70927023825015)) (.fork (leaf 52212482138) (.fork (leaf 56630687948871) (leaf 95117218521101)))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(incC true 11 22 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(endC h 25 true (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 631) (leaf 110511187435657)) (.fork (leaf 437334549187) (leaf 121509793800269))) (.fork (.fork (leaf 68727597867061) (leaf 4407711)) (.fork (leaf 57416523) (leaf 76425118900227)))) (.fork (.fork (.fork (leaf 18143888236565) (leaf 69826572574823)) (.fork (leaf 16516663028424859803) (leaf 138004481728715))) (.fork (.fork (leaf 4538777) (leaf 105015642808479)) (.fork (leaf 124801482776611) (leaf 931005867408065628105368862776))))) :=
  ⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 100617059360903) (leaf 58399683)) (.fork (leaf 11545476112387) (leaf 96218744217647))) (.fork (.fork (leaf 53332287348809) (leaf 747768376060085868192602570766)) (.fork (leaf 70927023611969) (leaf 85214097530891)))) (.fork (.fork (.fork (leaf 655) (leaf 112711552868493)) (.fork (leaf 56628540153895) (leaf 926053502972490749277473783862))) (.fork (.fork (leaf 4211023) (leaf 473577759523)) (.fork (leaf 99517816021045) (leaf 583))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(monoC true 31 11 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 43, 27, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(incC true 28 56 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 101716972740661) (leaf 56908557)) (.fork (leaf 4424129) (leaf 48856629288))) (.fork (.fork (leaf 55073325) (leaf 935920755438411884356153589818)) (.fork (leaf 64327403610181) (leaf 4497955)))) (.fork (.fork (.fork (leaf 4424105) (leaf 58384761)) (.fork (leaf 4555177) (leaf 140204713140347))) (.fork (.fork (leaf 95111849844781) (leaf 4243835)) (.fork (leaf 4555201) (leaf 55530505150469))))) :=
  ⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(monoC true 23 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 19 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 58] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(endC h 59 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4506001) (leaf 57729259741193)) (.fork (leaf 101716973494325) (leaf 593))) (.fork (.fork (leaf 4276533) (leaf 138003407855771)) (.fork (leaf 91818818592899) (leaf 57039645)))) (.fork (.fork (.fork (leaf 4432411) (leaf 70926889525345)) (.fork (leaf 16079778123998781467) (leaf 101716973658265))) (.fork (.fork (leaf 665) (leaf 35738356211759)) (.fork (leaf 473846227747) (.fork (leaf 1059748007188411278803332268172) (leaf 4424149)))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(monoC true 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 66527500755017) (leaf 52883652708)) (.fork (leaf 455456154355) (leaf 635))) (.fork (.fork (leaf 35737953558581) (leaf 713101822022495500225963294736)) (.fork (leaf 68727329169461) (leaf 4342093)))) (.fork (.fork (.fork (leaf 57449295) (leaf 106114751783085)) (.fork (leaf 1267728283084202655529647472768) (leaf 4243763))) (.fork (.fork (leaf 69826572574767) (leaf 56531679)) (.fork (leaf 792339658304644129070137081888) (leaf 114912858284177))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(monoC true 21 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 72019286728707)) (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 4210967) (leaf 55401045)) (.fork (leaf 615) (leaf 767577834835439090877182820374)))) (.fork (.fork (.fork (leaf 4309361) (leaf 1064700371365736244199323451438)) (.fork (leaf 35737416605737) (leaf 68726792233005))) (.fork (.fork (leaf 16516627844052246619) (leaf 1010224360840251973481320841240)) (.fork (leaf 139100905971885) (leaf 124801482793059))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(monoC true 15 4 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 5014110) (leaf 787387293610801321311109234718)) (.fork (leaf 96217938911367) (leaf 54303183))) (.fork (.fork (leaf 53331750395977) (leaf 99517413531813)) (.fork (leaf 58186665) (leaf 141304358985975)))) (.fork (.fork (.fork (leaf 4325759) (leaf 62129453998121)) (.fork (leaf 54494462076) (leaf 457066963705))) (.fork (.fork (leaf 4456887) (leaf 645)) (.fork (leaf 29140078370853) (leaf 66528440279095))))) :=
  ⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23, 15, 63, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(monoC true 9 3 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(incC true 17 35 6 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 827006209981051255601953816590) (leaf 138005018599603)) (.fork (leaf 57645927) (leaf 40134925950981))) (.fork (.fork (leaf 4407731) (leaf 68725718556749)) (.fork (leaf 569) (leaf 99509627953173)))) (.fork (.fork (.fork (leaf 4587977) (leaf 464718308107)) (.fork (leaf 46732801122309) (leaf 54876693))) (.fork (.fork (leaf 4210987) (leaf 137997233119347)) (.fork (leaf 48934106603603) (.fork (leaf 58384717) (leaf 4489643)))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(monoC true 12 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),⟨(endC h 37 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4227413) (leaf 140204578857083)) (.fork (leaf 70926889607285) (leaf 124808194449539))) (.fork (.fork (leaf 57731273482279) (leaf 55253571)) (.fork (leaf 4342025) (leaf 40669405231)))) (.fork (.fork (.fork (leaf 965653078595662189055595044870) (leaf 911196408632676376074215096368)) (.fork (leaf 57088803) (leaf 70926620958785))) (.fork (.fork (leaf 67627146567723) (leaf 56171187)) (.fork (leaf 4260193) (leaf 45501833335))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel)),(monoC true 14 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 4 (by decide)) (by decide +kernel)),(carry (bothC h 22 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel)),(monoC true 19 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel)),(carry (bothC h 58 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 87420906365063) (leaf 443509318355)) (.fork (leaf 58006419) (leaf 4555181))) (.fork (.fork (leaf 4440573) (leaf 4587989)) (.fork (leaf 69827243532351) (leaf 62129454227497)))) (.fork (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 639)) (.fork (leaf 1138976170883411369896697167948) (leaf 4530727))) (.fork (.fork (leaf 106114751766673) (leaf 53332555767885)) (.fork (leaf 16480616639220310139) (.fork (leaf 120407194820635) (leaf 45631544647683)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel)),(incC true 8 16 4 (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 46843117578) (leaf 4260161)) (.fork (leaf 448073278175) (leaf 4276521))) (.fork (.fork (leaf 114912724066449) (leaf 58384685)) (.fork (leaf 1158785629363639204299945443412) (leaf 51944013910)))) (.fork (.fork (.fork (leaf 87421443301511) (leaf 454248047345)) (.fork (leaf 629) (leaf 4210999))) (.fork (.fork (leaf 110512261111943) (leaf 67627683438675)) (.fork (leaf 822024830477183337389646970892) (leaf 4342043))))) :=
  ⟨⟨⟨⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel)),(endC h 21 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (missingC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel)),(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 16228362279233740827) (leaf 138004616012003)) (.fork (leaf 4473241) (leaf 461765157637))) (.fork (.fork (leaf 140200686117039) (leaf 124802288115811)) (.fork (leaf 114912858317001) (leaf 931005867666333555936184696888)))) (.fork (.fork (.fork (leaf 62128917192777) (leaf 58383297)) (.fork (leaf 66526426882133) (leaf 70927023743073))) (.fork (.fork (leaf 55958169) (leaf 4210959)) (.fork (leaf 101717107974313) (.fork (leaf 653) (leaf 53942691)))))) :=
  ⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),(incC true 20 41 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel)),(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 18 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(monoC true 7 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 56628003282983) (leaf 134705544077493)) (.fork (leaf 473443525411) (leaf 653673446877058986333161201670))) (.fork (.fork (leaf 99513654485013) (leaf 4596271)) (.fork (leaf 56892171) (leaf 1109271653573455062324326301760)))) (.fork (.fork (.fork (leaf 42336097181701) (leaf 129207851311203)) (.fork (leaf 990414901474535384244131266576) (leaf 55056939))) (.fork (.fork (leaf 95111044505643) (leaf 137996964552795)) (.fork (leaf 4456953) (leaf 1049843277800734667185996464168))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 841863303177095435342177665044)) (.fork (leaf 139105067163771) (leaf 95115071070253))) (.fork (.fork (leaf 4325755) (leaf 4596271)) (.fork (leaf 61029942616163) (leaf 4555235)))) (.fork (.fork (.fork (leaf 4571537) (leaf 452368769771)) (.fork (leaf 103915996749877) (leaf 599))) (.fork (.fork (leaf 91819355463811) (leaf 911196409186092209084383756336)) (.fork (leaf 112707257376845) (leaf 467402990357))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel)),(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel)),(incC true 24 49 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 53332287332425) (leaf 4210991)) (.fork (leaf 70926889394241) (leaf 67627280851043))) (.fork (.fork (leaf 15935627749403353115) (leaf 56138415)) (.fork (leaf 136901614280857) (leaf 871577492225609516479488393296)))) (.fork (.fork (.fork (leaf 69823350956087) (leaf 473980461859)) (.fork (leaf 4440493) (leaf 34637770743823))) (.fork (.fork (leaf 4473301) (leaf 69827243728959)) (.fork (leaf 57731273269289) (leaf 455590388467))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel)),(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 5218380)) (.fork (leaf 1138976170883411369896696709196) (leaf 106113677910169))) (.fork (.fork (leaf 470758843163) (leaf 106114751766697)) (.fork (leaf 67626341195803) (leaf 136903762026697)))) (.fork (.fork (.fork (leaf 4227357) (leaf 69826438291503)) (.fork (leaf 16476099295160590435) (leaf 139104127393965))) (.fork (.fork (leaf 463241732871) (leaf 125909315919971)) (.fork (leaf 792339655980340863884071403552) (.fork (leaf 54680061) (leaf 4301323)))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 21 42 8 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel)),⟨(monoC true 11 4 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 58384669) (leaf 97318390243373)) (.fork (leaf 4407803) (leaf 4309293))) (.fork (.fork (leaf 4268551) (leaf 4211047)) (.fork (leaf 56630151028807) (leaf 4506085)))) (.fork (.fork (.fork (leaf 55433817) (leaf 24740957888517)) (.fork (leaf 41877512257) (leaf 767577834835439091427274276886))) (.fork (.fork (leaf 1178595087991454503742496538716) (leaf 110510650499207)) (.fork (leaf 121510062301261) (leaf 4391281))))) :=
  ⟨⟨⟨⟨(endC h 13 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 15 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 31 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 57269049) (leaf 1064700371882249584611865968782)) (.fork (leaf 851768033450220264447797690392) (leaf 141304224751809))) (.fork (.fork (leaf 4243739) (leaf 812149115899509319876720771140)) (.fork (leaf 4506089) (leaf 56351433)))) (.fork (.fork (.fork (leaf 106115691372703) (leaf 5218911)) (.fork (leaf 4211007) (leaf 62128917192781))) (.fork (.fork (leaf 96218610196615) (leaf 476799378221)) (.fork (leaf 96218744414255) (leaf 141304358985919))))) :=
  ⟨⟨⟨⟨(monoC true 25 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 70927023808625) (leaf 136904835915977)) (.fork (leaf 55827081) (leaf 668530539777937239348428750854))) (.fork (.fork (leaf 43488321625) (leaf 4325689)) (.fork (leaf 1183547452611514839356069757022) (leaf 69826975162423)))) (.fork (.fork (.fork (leaf 472369652513) (leaf 68725718491165)) (.fork (leaf 38655893521) (leaf 99513654550581))) (.fork (.fork (leaf 56859399) (leaf 1109271653573446052925511303232)) (.fork (leaf 57731139264581) (leaf 55024167))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 27 55 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 23 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4309291) (leaf 1247920940039705221737177612408)) (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052))) (.fork (.fork (leaf 125907840344261) (leaf 61029808365607)) (.fork (leaf 117110136316053) (leaf 452771472107)))) (.fork (.fork (.fork (leaf 14844413698051) (leaf 139103053717709)) (.fork (leaf 4473223) (leaf 53002939))) (.fork (.fork (leaf 4227441) (leaf 467805692693)) (.fork (leaf 66526963769417) (.fork (leaf 141304358969537) (leaf 698225385127853240133640929290)))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 62129722466349) (leaf 15935667331822084195)) (.fork (leaf 1010224360840251973481186525208) (leaf 460288582399))) (.fork (.fork (leaf 681) (leaf 96217938927759)) (.fork (leaf 475322802985) (leaf 4235779)))) (.fork (.fork (.fork (leaf 57731139051561) (leaf 55777923)) (.fork (leaf 43085619283) (leaf 66524279119913))) (.fork (.fork (leaf 53746059) (leaf 54428711542787)) (.fork (leaf 138005152948451) (leaf 471966950177))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(incC true 29 59 10 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (bothC h 40 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 6 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel)),(incC true 27 55 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 68725987057741) (leaf 4555265)) (.fork (leaf 99513654485043) (leaf 136903761928345))) (.fork (.fork (leaf 4473289) (leaf 16223910910703919227)) (.fork (leaf 56711925) (leaf 4358465)))) (.fork (.fork (.fork (leaf 133606032564323) (leaf 4374825)) (.fork (leaf 137997098901611) (leaf 141303956185305))) (.fork (.fork (leaf 58384695) (leaf 141304224768245)) (.fork (leaf 1158778375661147563935220793428) (leaf 70927023825007))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel))⟩,⟨(monoC true 22 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 26 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 66528037642343) (leaf 128108608643239)) (.fork (leaf 100615582834823) (leaf 42414448713))) (.fork (.fork (leaf 110512261177481) (leaf 130305886822477)) (.fork (leaf 66528306044981) (leaf 4243789)))) (.fork (.fork (.fork (leaf 470356140827) (leaf 757673105447744466510940487698)) (.fork (leaf 136903762043081) (leaf 80823165411331))) (.fork (.fork (leaf 62129856897103) (leaf 16512158879041675419)) (.fork (leaf 4276553) (leaf 138004481728683))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 26 52 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4571545) (leaf 56498907)) (.fork (leaf 124802288148579) (leaf 54483429))) (.fork (.fork (leaf 114912858316945) (leaf 931005867666333557036501631032)) (.fork (leaf 478410187567) (leaf 37933755179011)))) (.fork (.fork (.fork (leaf 66526963769431) (leaf 70926889590897)) (.fork (leaf 136904835899593) (leaf 55990941))) (.fork (.fork (leaf 106115288703145) (leaf 871577492225609515379708264480)) (.fork (leaf 35738221977645) (.fork (leaf 57826173) (leaf 134702322065461)))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 31 62 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel)),⟨(monoC true 28 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 91818415939715) (leaf 466194883345)) (.fork (leaf 4456897) (leaf 4243813))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4424081)) (.fork (leaf 451160662759) (leaf 139105066262651)))) (.fork (.fork (.fork (leaf 4522489) (leaf 4456873)) (.fork (leaf 58384765) (leaf 70925010083873))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 64328208916533)) (.fork (leaf 470624609051) (leaf 97318524526737))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 13 26 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 61 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(incC true 26 52 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4276531) (leaf 51129237069837)) (.fork (leaf 1129071441200555326253214793800) (leaf 62129856700463))) (.fork (.fork (leaf 817101480593356630685620125706) (leaf 139104127590573)) (.fork (leaf 463107498759) (leaf 4260217)))) (.fork (.fork (.fork (leaf 72020360470531) (leaf 95119232573485)) (.fork (leaf 138004481400955) (leaf 4243757))) (.fork (.fork (leaf 886434585716887172541300916262) (leaf 4440549)) (.fork (leaf 55417431) (.fork (leaf 4555189) (leaf 41743278143)))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,⟨(incC true 21 42 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 5 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 767577834835439091427274178582) (leaf 84122371432583)) (.fork (leaf 53188935) (leaf 53328528777233))) (.fork (.fork (leaf 4334095) (leaf 57252663)) (.fork (leaf 4587991) (leaf 901291679798411096616602468428)))) (.fork (.fork (.fork (leaf 16512123694669062235) (leaf 1010224359954776731096469012504)) (.fork (leaf 56335047) (leaf 124801751228515))) (.fork (.fork (leaf 5014111) (leaf 54319569)) (.fork (leaf 62127843418185) (leaf 125906229502117))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 476665144109) (leaf 141304358985967)) (.fork (leaf 54628696190) (leaf 55810695))) (.fork (.fork (leaf 4473271) (leaf 43354087511)) (.fork (leaf 29140078338053) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (leaf 139104933028021) (leaf 472235418401)) (.fork (leaf 51132995575837) (leaf 38521659407))) (.fork (.fork (leaf 99513654517813) (leaf 1134023806189564056888371396682)) (.fork (leaf 112705109844037) (.fork (leaf 133606166782051) (leaf 54893079)))))) :=
  ⟨⟨⟨⟨(incC true 30 61 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 137997233119339) (leaf 4211027)) (.fork (leaf 1247918824308831417896466317432) (leaf 58384719))) (.fork (.fork (leaf 4506027) (leaf 4243797)) (.fork (leaf 140204578791547) (leaf 4473299)))) (.fork (.fork (.fork (leaf 70926889607277) (leaf 688339999733882083300511727622)) (.fork (leaf 124808731320451) (leaf 65428391780451))) (.fork (.fork (leaf 50467438656) (leaf 116008879808643)) (.fork (leaf 452637237995) (leaf 134702322327605))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 31 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 69825498701903) (leaf 4972590)) (.fork (leaf 4407687) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 467671458581) (leaf 26941189365801)) (.fork (leaf 70926084087873) (leaf 119311039013063)))) (.fork (.fork (.fork (leaf 62129722662957) (leaf 460154348287)) (.fork (leaf 138001528610971) (leaf 4292961))) (.fork (.fork (leaf 679) (leaf 96216999387271)) (.fork (leaf 475188568873) (leaf 4465183))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 24 49 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,⟨(incC true 29 59 9 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 945862961526514563876414799934) (leaf 118210990497927)) (.fork (leaf 53689057392) (leaf 455858856691))) (.fork (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169)) (.fork (leaf 66524816023605) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (leaf 57596769) (leaf 4342045)) (.fork (leaf 16476112489837125755) (leaf 56695539))) (.fork (.fork (leaf 4292929) (leaf 4309289)) (.fork (leaf 137997233135739) (leaf 52232641470487))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 55 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 27 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4555259) (leaf 1158785629216065251710269030484)) (.fork (leaf 4391293) (leaf 42280214599))) (.fork (.fork (leaf 4440541) (leaf 92919001391241)) (.fork (leaf 67627683438643) (leaf 1025081454921766890906921844766)))) (.fork (.fork (.fork (leaf 4374811) (leaf 16223858129850556443)) (.fork (leaf 138004750229731) (leaf 4522393))) (.fork (.fork (leaf 140200686117023) (leaf 931005867666333557035696324664)) (.fork (leaf 127004935774343) (.fork (leaf 478275953455) (leaf 7147429601283)))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel)),⟨(incC true 31 62 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 140204578824415) (leaf 70927023743041)) (.fork (leaf 55974555) (leaf 101717107974297))) (.fork (.fork (leaf 43891023967) (leaf 57809787)) (.fork (leaf 39058595863) (leaf 762606125262424593148619816980)))) (.fork (.fork (.fork (leaf 78624276406403) (leaf 466060649233)) (.fork (leaf 1109252612881106658073752371264) (leaf 881482221023039860632889884708))) (.fork (.fork (leaf 55531042054213) (leaf 133605898084451)) (.fork (leaf 990405230067978467210733617168) (leaf 451026428647))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 18 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 46 (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,⟨(carry (bothC h 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 95110776053797) (leaf 4473337)) (.fork (leaf 1049828770395719859609753681960) (leaf 58384753))) (.fork (.fork (leaf 4407723) (leaf 841863304062557166928214507588)) (.fork (leaf 139105067032699) (leaf 119311441764563)))) (.fork (.fork (.fork (leaf 4358523) (leaf 65427989127267)) (.fork (leaf 50064736314) (leaf 4588003))) (.fork (.fork (leaf 4276489) (leaf 53332690001999)) (.fork (leaf 40266702889) (leaf 4374837))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 19 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 911196409186092210183895384112)) (.fork (leaf 112705378295821) (leaf 57072417))) (.fork (.fork (leaf 66526963769429) (leaf 70926621089889)) (.fork (leaf 136904835670185) (leaf 88520954912905)))) (.fork (.fork (.fork (leaf 56154801) (leaf 443375084243)) (.fork (leaf 62127843434573) (leaf 57990033))) (.fork (.fork (leaf 4489645) (leaf 1257824460501553204927940493436)) (.fork (leaf 61027123585067) (leaf 4522453))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 19 6 (by decide)),(incC true 8 16 3 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 66528037642341) (leaf 53286355050)) (.fork (leaf 118209782145159) (leaf 55630449))) (.fork (.fork (leaf 1084509830141125496230477217846) (leaf 66524279136309)) (.fork (leaf 1138976170440675999679115264076) (leaf 4243829)))) (.fork (.fork (.fork (leaf 97318390276241) (leaf 67626072694811)) (.fork (leaf 1267728283084220674327277469824) (leaf 119311307448473))) (.fork (.fork (leaf 4243741) (leaf 61029808201775)) (.fork (leaf 4211019) (.fork (leaf 14844950634499) (leaf 127008827564131)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 447939044063) (leaf 4227369)) (.fork (leaf 4325753) (leaf 103915728511021))) (.fork (.fork (leaf 4440571) (leaf 4358445)) (.fork (leaf 4292989) (leaf 4555237)))) (.fork (.fork (.fork (leaf 454113813233) (leaf 42334217674757)) (.fork (leaf 625) (leaf 767577834835439091427274276902))) (.fork (.fork (leaf 92919001325703) (leaf 130306155323469)) (.fork (leaf 67627817787491) (leaf 62126769446957))))) :=
  ⟨⟨⟨⟨(incC true 11 22 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 15 31 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 136903762043093) (leaf 4424089)) (.fork (leaf 461630923525) (leaf 445120127705))) (.fork (.fork (leaf 53331750395921) (leaf 58219437)) (.fork (leaf 70927023808609) (leaf 136904835915945)))) (.fork (.fork (.fork (leaf 457335431929) (leaf 4571575)) (.fork (leaf 649) (leaf 4374841))) (.fork (.fork (leaf 30239724216359) (leaf 827006209981051255601953849414)) (.fork (leaf 139104664461493) (leaf 577))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 7 (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 17 35 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4407755)) (.fork (leaf 56875785) (leaf 1109271653573455062323789299776))) (.fork (.fork (leaf 64328745918563) (leaf 46734412161093)) (.fork (leaf 133606435217507) (leaf 990414902064898750246649167888)))) (.fork (.fork (.fork (leaf 55040553) (leaf 4358443)) (.fork (leaf 137996964618331) (leaf 1049843277800703140339202981928))) (.fork (.fork (leaf 58384737) (leaf 4342101)) (.fork (leaf 138005018534011) (leaf 97318389293101))))) :=
  ⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 13 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 47 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 125908377215173) (leaf 65427854876743)) (.fork (leaf 23641312026627) (leaf 4440501))) (.fork (.fork (leaf 4260209) (leaf 112707257475149)) (.fork (leaf 88521357615247) (leaf 57219891)))) (.fork (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 62125695688749)) (.fork (leaf 128107668906183) (leaf 1208304440598833875863278780520))) (.fork (.fork (leaf 1010224360840251973481320742936) (leaf 106115557138605)) (.fork (leaf 4366867) (.fork (leaf 46173003905) (leaf 124806046703747)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),⟨(carry (bothC h 63 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 58039191) (leaf 4268551)) (.fork (leaf 66528037642313) (leaf 643))) (.fork (.fork (leaf 140202699514015) (leaf 54429248413699)) (.fork (leaf 4440525) (leaf 69827109511223)))) (.fork (.fork (.fork (leaf 138005287166179) (leaf 57629541)) (.fork (leaf 53332555702301) (leaf 99509896421429))) (.fork (.fork (leaf 4506057) (leaf 464584073995)) (.fork (leaf 29139004465157) (leaf 47380054034))))) :=
  ⟨⟨⟨⟨(monoC true 29 11 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4374849) (leaf 125909316690019)) (.fork (leaf 54843921) (leaf 737863646672391243276268879882))) (.fork (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522)) (.fork (leaf 58384705) (leaf 141304224768237)))) (.fork (.fork (.fork (leaf 34637770743847) (leaf 1158785629363652716749034913876)) (.fork (leaf 70927023824991) (leaf 62129454243913))) (.fork (.fork (leaf 118207768879239) (leaf 633)) (.fork (leaf 110512261243017) (.fork (leaf 112713163448397) (leaf 66528305913909)))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,⟨(endC h 31 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 57432909) (leaf 4276569)) (.fork (leaf 99517815234611) (leaf 119311441666201))) (.fork (.fork (leaf 89619258433539) (leaf 51129505521691)) (.fork (leaf 1129071441495734758279226654792) (leaf 62129856897071)))) (.fork (.fork (.fork (leaf 56515293) (leaf 54499815)) (.fork (leaf 931005867666333557036501762104) (leaf 127005338427527))) (.fork (.fork (leaf 7129) (leaf 70926889590881)) (.fork (leaf 85218258296859) (leaf 48933166964745))))) :=
  ⟨⟨⟨⟨(monoC true 26 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 21 6 (by decide)),(monoC true 10 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 4] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 136904835899561) (leaf 106115288703129)) (.fork (leaf 33538661785629) (leaf 473711993635))) (.fork (.fork (leaf 103916265447477) (leaf 138003542139035)) (.fork (leaf 56924943) (leaf 4489665)))) (.fork (.fork (.fork (leaf 49259331630) (leaf 55531042086981)) (.fork (leaf 4407779) (leaf 4456849))) (.fork (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)) (.fork (leaf 4555257) (.fork (leaf 4473257) (leaf 58384767)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 22 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 841863304062557165278745624596)) (.fork (leaf 4588025) (leaf 4211067))) (.fork (.fork (leaf 4522433) (leaf 4309349)) (.fork (leaf 46734412128261) (leaf 4440547)))) (.fork (.fork (.fork (leaf 4489617) (leaf 101716973625397)) (.fork (leaf 39729766433) (leaf 4243765))) (.fork (.fork (leaf 138003676356763) (leaf 466329117457)) (.fork (leaf 70926889590849) (leaf 16084282273381965851))))) (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 56007327)) (.fork (leaf 136902151184565) (leaf 871577492225609516479488327712))) (.fork (.fork (leaf 44562194537) (leaf 68723570810925)) (.fork (leaf 56628540203047) (leaf 4211063)))) (.fork (.fork (.fork (leaf 57842559) (leaf 130303738880045)) (.fork (leaf 141304224768221) (leaf 25841409253391))) (.fork (.fork (leaf 62129454243881) (leaf 52615184480)) (.fork (leaf 131407143526599) (leaf 42548682827)))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 68727329300533)) (.fork (leaf 470490374939) (leaf 97318524526761))) (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 4210995)) (.fork (leaf 136903762043033) (leaf 107211444477955)))) (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 69826572574799)) (.fork (leaf 140200551768223) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 54516201) (leaf 931005867666333557036501762136)) (.fork (leaf 72018749857795) (leaf 4391253))))) (.fork (.fork (.fork (.fork (leaf 138005018271867) (leaf 130303738617901)) (.fork (leaf 68727732019293) (leaf 125908377247941))) (.fork (.fork (leaf 65427854876711) (leaf 51004375112)) (.fork (leaf 1198399711211152762293703704676) (leaf 41206341687)))) (.fork (.fork (.fork (leaf 4292977) (leaf 112706183602189)) (.fork (leaf 105014166282395) (leaf 57236277))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 59930162339885)) (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 56318661) (leaf 689)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 475457037097)) (.fork (leaf 4588029) (leaf 66528037642281))) (.fork (.fork (leaf 54225993848) (leaf 55794309)) (.fork (leaf 4407735) (leaf 43219853397)))) (.fork (.fork (.fork (leaf 772530199529286403885239697432) (leaf 440421933773)) (.fork (leaf 66528440279127) (leaf 138005018599635))) (.fork (.fork (leaf 472101184289) (leaf 1074605100974805312646807699506)) (.fork (leaf 68725987057693) (leaf 38118957065))))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 120409073868827)) (.fork (leaf 56728311) (leaf 46732801187861))) (.fork (.fork (leaf 4399639) (leaf 125909316427875)) (.fork (leaf 54860307) (leaf 95119231787051)))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 58384713)) (.fork (leaf 4440491) (leaf 139105066770555))) (.fork (.fork (leaf 4407763) (leaf 4391291)) (.fork (leaf 57731273482311) (leaf 452503003883)))))) (.fork (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 69825498701911)) (.fork (leaf 601) (leaf 109412615250051))) (.fork (.fork (leaf 911196409186092210184163819568) (leaf 467537224469)) (.fork (leaf 70926621089857) (leaf 119310502125765)))) (.fork (.fork (.fork (leaf 67627146567755) (leaf 460020114175)) (.fork (leaf 69823350956079) (leaf 475054334761))) (.fork (.fork (leaf 4506029) (leaf 96211495673899)) (.fork (leaf 4538837) (leaf 69827243663423))))) (.fork (.fork (.fork (.fork (leaf 113812943986823) (leaf 62129454227529)) (.fork (leaf 455724622579) (leaf 1084509830362490931464203583542))) (.fork (.fork (leaf 42817151055) (leaf 35737953542185)) (.fork (leaf 1138971334737397541162416439372) (leaf 106113677910161)))) (.fork (.fork (.fork (leaf 470893077275) (leaf 67626072629275)) (.fork (leaf 99509627953203) (leaf 136903762026649))) (.fork (.fork (leaf 107213323526147) (leaf 4292893)) (.fork (leaf 4243787) (.fork (leaf 102815008776219) (leaf 56679153))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 28039358603267) (leaf 141304358510783)) (.fork (leaf 129207850852451) (leaf 4227393))) (.fork (.fork (leaf 4563499) (leaf 54696447)) (.fork (leaf 4260137) (leaf 4358521)))) (.fork (.fork (.fork (leaf 58384681) (leaf 4374829)) (.fork (leaf 1158785629363652716748094996564) (leaf 4325757))) (.fork (.fork (leaf 4276583) (leaf 51809779796)) (.fork (leaf 56630687899719) (leaf 4588005))))) (.fork (.fork (.fork (.fork (leaf 55450203) (leaf 42334217805837)) (.fork (leaf 42145980485) (leaf 767577832769376733023948816406))) (.fork (.fork (leaf 110511187370119) (leaf 114912723574861)) (.fork (leaf 67627952005219) (leaf 57285435)))) (.fork (.fork (.fork (leaf 4407727) (leaf 62125695672337)) (.fork (leaf 119311441764505) (leaf 4325659))) (.fork (.fork (leaf 4456857) (leaf 56367819)) (.fork (leaf 106115691307167) (leaf 124801751244899)))))) (.fork (.fork (.fork (.fork (.fork (leaf 62127843418129) (leaf 100616656707719)) (.fork (leaf 476933612333) (leaf 70927023808577))) (.fork (.fork (leaf 128108608430249) (leaf 106115288719541)) (.fork (leaf 43756789853) (leaf 4407775)))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 53926305)) (.fork (leaf 99513654485029) (leaf 48453926946))) (.fork (.fork (leaf 55530505183301) (leaf 129207851573347)) (.fork (leaf 990414902064831194602836918288) (leaf 450892194535))))) (.fork (.fork (.fork (.fork (leaf 4374827) (leaf 4342099)) (.fork (leaf 1049843277505555235159850156072) (leaf 58384741))) (.fork (.fork (leaf 4571561) (leaf 841863304062557166928214507540)) (.fork (leaf 139105067229307) (leaf 95111044505613)))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4292987)) (.fork (leaf 49796268086) (leaf 4506083))) (.fork (.fork (leaf 4538769) (leaf 4227337)) (.fork (leaf 134702591025205) (.fork (leaf 40132468775) (leaf 138003407790235)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 112706183635021)) (.fork (leaf 57056031) (leaf 1163737993836125587323841855574))) (.fork (.fork (leaf 70926889525313) (leaf 15940131898786537499)) (.fork (leaf 136901614280873) (leaf 871577491081897872010833952800)))) (.fork (.fork (.fork (leaf 4440533) (leaf 69827243728991)) (.fork (leaf 66527500754985) (leaf 55614063))) (.fork (.fork (leaf 42682916941) (leaf 31339772813353)) (.fork (leaf 53565813) (leaf 4227361))))) (.fork (.fork (.fork (.fork (leaf 921101138278652443468940214356) (leaf 88521357598865)) (.fork (leaf 57465681) (leaf 67626206978075))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 1129066605497276867736515969096)) (.fork (leaf 16480603444543774819) (leaf 130307497500845)))) (.fork (.fork (.fork (leaf 56548065) (leaf 792339658304644129070137147440)) (.fork (leaf 54663675) (leaf 732911281978543932467369525284))) (.fork (.fork (leaf 4276601) (leaf 130303739125805)) (.fork (leaf 1252872095844639916863203786938) (leaf 4292909)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 51407077454)) (.fork (leaf 4473317) (leaf 453979579121))) (.fork (.fork (leaf 623) (leaf 92918464454791)) (.fork (leaf 53330676293661) (leaf 4358513)))) (.fork (.fork (.fork (leaf 105014032031895) (leaf 1064685864255900868649226977326)) (.fork (leaf 62125695672361) (leaf 4210971))) (.fork (.fork (leaf 4227437) (leaf 4473321)) (.fork (leaf 1010214688548219814063071363096) (leaf 461496689413))))) (.fork (.fork (.fork (.fork (leaf 106115691372719) (leaf 42686259806)) (.fork (leaf 70927023349823) (leaf 113811198697607))) (.fork (.fork (leaf 444985893593) (leaf 100617059377319)) (.fork (leaf 58203051) (leaf 141304358985951)))) (.fork (.fork (.fork (leaf 457201197817) (leaf 668530540958528860065840054278)) (.fork (leaf 4522423) (leaf 647))) (.fork (.fork (leaf 55528894341157) (leaf 69826975162455)) (.fork (leaf 136905641205941) (.fork (leaf 106113677861009) (leaf 57662313)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68725718556701) (leaf 575)) (.fork (leaf 4530727) (leaf 464852542219))) (.fork (.fork (leaf 48051224604) (leaf 990414902064898750246514917392)) (.fork (leaf 4292907) (leaf 137997233119323)))) (.fork (.fork (.fork (leaf 4243795) (leaf 1247920940039705221736103870584)) (.fork (leaf 1049843277800734667185862017064) (leaf 58384725))) (.fork (.fork (leaf 4276565) (leaf 140204578660475)) (.fork (leaf 70926889607261) (leaf 117111747322053))))) (.fork (.fork (.fork (.fork (leaf 61029808365639) (leaf 50601672770)) (.fork (leaf 14844279480323) (leaf 1079557465668652625655670014100))) (.fork (.fork (leaf 4972718) (leaf 65424633258023)) (.fork (leaf 911196409186092210184164016208) (leaf 112707257344069)))) (.fork (.fork (.fork (leaf 57105189) (leaf 35737416622125)) (.fork (leaf 4407767) (leaf 68727060930605))) (.fork (.fork (leaf 15940171481205268579) (leaf 1208302022488926717672722595944)) (.fork (leaf 56187573) (leaf 138001260109979)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325729) (leaf 45636067449)) (.fork (leaf 69823216672815) (leaf 113809185431687))) (.fork (.fork (leaf 58022805) (leaf 4235779)) (.fork (leaf 4211071) (leaf 127007083520135)))) (.fork (.fork (.fork (leaf 66527500738601) (leaf 53823291506)) (.fork (leaf 53332690018337) (leaf 641))) (.fork (.fork (leaf 128106594902153) (leaf 69827109511271)) (.fork (leaf 57613155) (leaf 53332555767837))))) (.fork (.fork (.fork (.fork (leaf 4522497) (leaf 4432411)) (.fork (leaf 4374813) (leaf 4456905))) (.fork (.fork (leaf 16228415060087103611) (leaf 4342091)) (.fork (leaf 464449839883) (leaf 4325697)))) (.fork (.fork (.fork (leaf 129207986053219) (leaf 448207512287)) (.fork (leaf 137997098901619) (leaf 58384693))) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 70927023825015)) (.fork (leaf 52212482138) (.fork (leaf 56630687948871) (leaf 95117218521101)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 631) (leaf 110511187435657)) (.fork (leaf 437334549187) (leaf 121509793800269))) (.fork (.fork (leaf 68727597867061) (leaf 4407711)) (.fork (leaf 57416523) (leaf 76425118900227)))) (.fork (.fork (.fork (leaf 18143888236565) (leaf 69826572574823)) (.fork (leaf 16516663028424859803) (leaf 138004481728715))) (.fork (.fork (leaf 4538777) (leaf 105015642808479)) (.fork (leaf 124801482776611) (leaf 931005867408065628105368862776))))) (.fork (.fork (.fork (.fork (leaf 100617059360903) (leaf 58399683)) (.fork (leaf 11545476112387) (leaf 96218744217647))) (.fork (.fork (leaf 53332287348809) (leaf 747768376060085868192602570766)) (.fork (leaf 70927023611969) (leaf 85214097530891)))) (.fork (.fork (.fork (leaf 655) (leaf 112711552868493)) (.fork (leaf 56628540153895) (leaf 926053502972490749277473783862))) (.fork (.fork (leaf 4211023) (leaf 473577759523)) (.fork (leaf 99517816021045) (leaf 583)))))) (.fork (.fork (.fork (.fork (.fork (leaf 101716972740661) (leaf 56908557)) (.fork (leaf 4424129) (leaf 48856629288))) (.fork (.fork (leaf 55073325) (leaf 935920755438411884356153589818)) (.fork (leaf 64327403610181) (leaf 4497955)))) (.fork (.fork (.fork (leaf 4424105) (leaf 58384761)) (.fork (leaf 4555177) (leaf 140204713140347))) (.fork (.fork (leaf 95111849844781) (leaf 4243835)) (.fork (leaf 4555201) (leaf 55530505150469))))) (.fork (.fork (.fork (.fork (leaf 4506001) (leaf 57729259741193)) (.fork (leaf 101716973494325) (leaf 593))) (.fork (.fork (leaf 4276533) (leaf 138003407855771)) (.fork (leaf 91818818592899) (leaf 57039645)))) (.fork (.fork (.fork (leaf 4432411) (leaf 70926889525345)) (.fork (leaf 16079778123998781467) (leaf 101716973658265))) (.fork (.fork (leaf 665) (leaf 35738356211759)) (.fork (leaf 473846227747) (.fork (leaf 1059748007188411278803332268172) (leaf 4424149))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66527500755017) (leaf 52883652708)) (.fork (leaf 455456154355) (leaf 635))) (.fork (.fork (leaf 35737953558581) (leaf 713101822022495500225963294736)) (.fork (leaf 68727329169461) (leaf 4342093)))) (.fork (.fork (.fork (leaf 57449295) (leaf 106114751783085)) (.fork (leaf 1267728283084202655529647472768) (leaf 4243763))) (.fork (.fork (leaf 69826572574767) (leaf 56531679)) (.fork (leaf 792339658304644129070137081888) (leaf 114912858284177))))) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 72019286728707)) (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 4210967) (leaf 55401045)) (.fork (leaf 615) (leaf 767577834835439090877182820374)))) (.fork (.fork (.fork (leaf 4309361) (leaf 1064700371365736244199323451438)) (.fork (leaf 35737416605737) (leaf 68726792233005))) (.fork (.fork (leaf 16516627844052246619) (leaf 1010224360840251973481320841240)) (.fork (leaf 139100905971885) (leaf 124801482793059)))))) (.fork (.fork (.fork (.fork (.fork (leaf 5014110) (leaf 787387293610801321311109234718)) (.fork (leaf 96217938911367) (leaf 54303183))) (.fork (.fork (leaf 53331750395977) (leaf 99517413531813)) (.fork (leaf 58186665) (leaf 141304358985975)))) (.fork (.fork (.fork (leaf 4325759) (leaf 62129453998121)) (.fork (leaf 54494462076) (leaf 457066963705))) (.fork (.fork (leaf 4456887) (leaf 645)) (.fork (leaf 29140078370853) (leaf 66528440279095))))) (.fork (.fork (.fork (.fork (leaf 827006209981051255601953816590) (leaf 138005018599603)) (.fork (leaf 57645927) (leaf 40134925950981))) (.fork (.fork (leaf 4407731) (leaf 68725718556749)) (.fork (leaf 569) (leaf 99509627953173)))) (.fork (.fork (.fork (leaf 4587977) (leaf 464718308107)) (.fork (leaf 46732801122309) (leaf 54876693))) (.fork (.fork (leaf 4210987) (leaf 137997233119347)) (.fork (leaf 48934106603603) (.fork (leaf 58384717) (leaf 4489643)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227413) (leaf 140204578857083)) (.fork (leaf 70926889607285) (leaf 124808194449539))) (.fork (.fork (leaf 57731273482279) (leaf 55253571)) (.fork (leaf 4342025) (leaf 40669405231)))) (.fork (.fork (.fork (leaf 965653078595662189055595044870) (leaf 911196408632676376074215096368)) (.fork (leaf 57088803) (leaf 70926620958785))) (.fork (.fork (leaf 67627146567723) (leaf 56171187)) (.fork (leaf 4260193) (leaf 45501833335))))) (.fork (.fork (.fork (.fork (leaf 87420906365063) (leaf 443509318355)) (.fork (leaf 58006419) (leaf 4555181))) (.fork (.fork (leaf 4440573) (leaf 4587989)) (.fork (leaf 69827243532351) (leaf 62129454227497)))) (.fork (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 639)) (.fork (leaf 1138976170883411369896697167948) (leaf 4530727))) (.fork (.fork (leaf 106114751766673) (leaf 53332555767885)) (.fork (leaf 16480616639220310139) (.fork (leaf 120407194820635) (leaf 45631544647683))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46843117578) (leaf 4260161)) (.fork (leaf 448073278175) (leaf 4276521))) (.fork (.fork (leaf 114912724066449) (leaf 58384685)) (.fork (leaf 1158785629363639204299945443412) (leaf 51944013910)))) (.fork (.fork (.fork (leaf 87421443301511) (leaf 454248047345)) (.fork (leaf 629) (leaf 4210999))) (.fork (.fork (leaf 110512261111943) (leaf 67627683438675)) (.fork (leaf 822024830477183337389646970892) (leaf 4342043))))) (.fork (.fork (.fork (.fork (leaf 16228362279233740827) (leaf 138004616012003)) (.fork (leaf 4473241) (leaf 461765157637))) (.fork (.fork (leaf 140200686117039) (leaf 124802288115811)) (.fork (leaf 114912858317001) (leaf 931005867666333555936184696888)))) (.fork (.fork (.fork (leaf 62128917192777) (leaf 58383297)) (.fork (leaf 66526426882133) (leaf 70927023743073))) (.fork (.fork (leaf 55958169) (leaf 4210959)) (.fork (leaf 101717107974313) (.fork (leaf 653) (leaf 53942691))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628003282983) (leaf 134705544077493)) (.fork (leaf 473443525411) (leaf 653673446877058986333161201670))) (.fork (.fork (leaf 99513654485013) (leaf 4596271)) (.fork (leaf 56892171) (leaf 1109271653573455062324326301760)))) (.fork (.fork (.fork (leaf 42336097181701) (leaf 129207851311203)) (.fork (leaf 990414901474535384244131266576) (leaf 55056939))) (.fork (.fork (leaf 95111044505643) (leaf 137996964552795)) (.fork (leaf 4456953) (leaf 1049843277800734667185996464168))))) (.fork (.fork (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 841863303177095435342177665044)) (.fork (leaf 139105067163771) (leaf 95115071070253))) (.fork (.fork (leaf 4325755) (leaf 4596271)) (.fork (leaf 61029942616163) (leaf 4555235)))) (.fork (.fork (.fork (leaf 4571537) (leaf 452368769771)) (.fork (leaf 103915996749877) (leaf 599))) (.fork (.fork (leaf 91819355463811) (leaf 911196409186092209084383756336)) (.fork (leaf 112707257376845) (leaf 467402990357)))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332287332425) (leaf 4210991)) (.fork (leaf 70926889394241) (leaf 67627280851043))) (.fork (.fork (leaf 15935627749403353115) (leaf 56138415)) (.fork (leaf 136901614280857) (leaf 871577492225609516479488393296)))) (.fork (.fork (.fork (leaf 69823350956087) (leaf 473980461859)) (.fork (leaf 4440493) (leaf 34637770743823))) (.fork (.fork (leaf 4473301) (leaf 69827243728959)) (.fork (leaf 57731273269289) (leaf 455590388467))))) (.fork (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 5218380)) (.fork (leaf 1138976170883411369896696709196) (leaf 106113677910169))) (.fork (.fork (leaf 470758843163) (leaf 106114751766697)) (.fork (leaf 67626341195803) (leaf 136903762026697)))) (.fork (.fork (.fork (leaf 4227357) (leaf 69826438291503)) (.fork (leaf 16476099295160590435) (leaf 139104127393965))) (.fork (.fork (leaf 463241732871) (leaf 125909315919971)) (.fork (leaf 792339655980340863884071403552) (.fork (leaf 54680061) (leaf 4301323)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 58384669) (leaf 97318390243373)) (.fork (leaf 4407803) (leaf 4309293))) (.fork (.fork (leaf 4268551) (leaf 4211047)) (.fork (leaf 56630151028807) (leaf 4506085)))) (.fork (.fork (.fork (leaf 55433817) (leaf 24740957888517)) (.fork (leaf 41877512257) (leaf 767577834835439091427274276886))) (.fork (.fork (leaf 1178595087991454503742496538716) (leaf 110510650499207)) (.fork (leaf 121510062301261) (leaf 4391281))))) (.fork (.fork (.fork (.fork (leaf 57269049) (leaf 1064700371882249584611865968782)) (.fork (leaf 851768033450220264447797690392) (leaf 141304224751809))) (.fork (.fork (leaf 4243739) (leaf 812149115899509319876720771140)) (.fork (leaf 4506089) (leaf 56351433)))) (.fork (.fork (.fork (leaf 106115691372703) (leaf 5218911)) (.fork (leaf 4211007) (leaf 62128917192781))) (.fork (.fork (leaf 96218610196615) (leaf 476799378221)) (.fork (leaf 96218744414255) (leaf 141304358985919)))))) (.fork (.fork (.fork (.fork (.fork (leaf 70927023808625) (leaf 136904835915977)) (.fork (leaf 55827081) (leaf 668530539777937239348428750854))) (.fork (.fork (leaf 43488321625) (leaf 4325689)) (.fork (leaf 1183547452611514839356069757022) (leaf 69826975162423)))) (.fork (.fork (.fork (leaf 472369652513) (leaf 68725718491165)) (.fork (leaf 38655893521) (leaf 99513654550581))) (.fork (.fork (leaf 56859399) (leaf 1109271653573446052925511303232)) (.fork (leaf 57731139264581) (leaf 55024167))))) (.fork (.fork (.fork (.fork (leaf 4309291) (leaf 1247920940039705221737177612408)) (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052))) (.fork (.fork (leaf 125907840344261) (leaf 61029808365607)) (.fork (leaf 117110136316053) (leaf 452771472107)))) (.fork (.fork (.fork (leaf 14844413698051) (leaf 139103053717709)) (.fork (leaf 4473223) (leaf 53002939))) (.fork (.fork (leaf 4227441) (leaf 467805692693)) (.fork (leaf 66526963769417) (.fork (leaf 141304358969537) (leaf 698225385127853240133640929290))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129722466349) (leaf 15935667331822084195)) (.fork (leaf 1010224360840251973481186525208) (leaf 460288582399))) (.fork (.fork (leaf 681) (leaf 96217938927759)) (.fork (leaf 475322802985) (leaf 4235779)))) (.fork (.fork (.fork (leaf 57731139051561) (leaf 55777923)) (.fork (leaf 43085619283) (leaf 66524279119913))) (.fork (.fork (leaf 53746059) (leaf 54428711542787)) (.fork (leaf 138005152948451) (leaf 471966950177))))) (.fork (.fork (.fork (.fork (leaf 68725987057741) (leaf 4555265)) (.fork (leaf 99513654485043) (leaf 136903761928345))) (.fork (.fork (leaf 4473289) (leaf 16223910910703919227)) (.fork (leaf 56711925) (leaf 4358465)))) (.fork (.fork (.fork (leaf 133606032564323) (leaf 4374825)) (.fork (leaf 137997098901611) (leaf 141303956185305))) (.fork (.fork (leaf 58384695) (leaf 141304224768245)) (.fork (leaf 1158778375661147563935220793428) (leaf 70927023825007)))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528037642343) (leaf 128108608643239)) (.fork (leaf 100615582834823) (leaf 42414448713))) (.fork (.fork (leaf 110512261177481) (leaf 130305886822477)) (.fork (leaf 66528306044981) (leaf 4243789)))) (.fork (.fork (.fork (leaf 470356140827) (leaf 757673105447744466510940487698)) (.fork (leaf 136903762043081) (leaf 80823165411331))) (.fork (.fork (leaf 62129856897103) (leaf 16512158879041675419)) (.fork (leaf 4276553) (leaf 138004481728683))))) (.fork (.fork (.fork (.fork (leaf 4571545) (leaf 56498907)) (.fork (leaf 124802288148579) (leaf 54483429))) (.fork (.fork (leaf 114912858316945) (leaf 931005867666333557036501631032)) (.fork (leaf 478410187567) (leaf 37933755179011)))) (.fork (.fork (.fork (leaf 66526963769431) (leaf 70926889590897)) (.fork (leaf 136904835899593) (leaf 55990941))) (.fork (.fork (leaf 106115288703145) (leaf 871577492225609515379708264480)) (.fork (leaf 35738221977645) (.fork (leaf 57826173) (leaf 134702322065461)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 91818415939715) (leaf 466194883345)) (.fork (leaf 4456897) (leaf 4243813))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4424081)) (.fork (leaf 451160662759) (leaf 139105066262651)))) (.fork (.fork (.fork (leaf 4522489) (leaf 4456873)) (.fork (leaf 58384765) (leaf 70925010083873))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 64328208916533)) (.fork (leaf 470624609051) (leaf 97318524526737))))) (.fork (.fork (.fork (.fork (leaf 4276531) (leaf 51129237069837)) (.fork (leaf 1129071441200555326253214793800) (leaf 62129856700463))) (.fork (.fork (leaf 817101480593356630685620125706) (leaf 139104127590573)) (.fork (leaf 463107498759) (leaf 4260217)))) (.fork (.fork (.fork (leaf 72020360470531) (leaf 95119232573485)) (.fork (leaf 138004481400955) (leaf 4243757))) (.fork (.fork (leaf 886434585716887172541300916262) (leaf 4440549)) (.fork (leaf 55417431) (.fork (leaf 4555189) (leaf 41743278143))))))) (.fork (.fork (.fork (.fork (.fork (leaf 767577834835439091427274178582) (leaf 84122371432583)) (.fork (leaf 53188935) (leaf 53328528777233))) (.fork (.fork (leaf 4334095) (leaf 57252663)) (.fork (leaf 4587991) (leaf 901291679798411096616602468428)))) (.fork (.fork (.fork (leaf 16512123694669062235) (leaf 1010224359954776731096469012504)) (.fork (leaf 56335047) (leaf 124801751228515))) (.fork (.fork (leaf 5014111) (leaf 54319569)) (.fork (leaf 62127843418185) (leaf 125906229502117))))) (.fork (.fork (.fork (.fork (leaf 476665144109) (leaf 141304358985967)) (.fork (leaf 54628696190) (leaf 55810695))) (.fork (.fork (leaf 4473271) (leaf 43354087511)) (.fork (leaf 29140078338053) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (leaf 139104933028021) (leaf 472235418401)) (.fork (leaf 51132995575837) (leaf 38521659407))) (.fork (.fork (leaf 99513654517813) (leaf 1134023806189564056888371396682)) (.fork (leaf 112705109844037) (.fork (leaf 133606166782051) (leaf 54893079)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137997233119339) (leaf 4211027)) (.fork (leaf 1247918824308831417896466317432) (leaf 58384719))) (.fork (.fork (leaf 4506027) (leaf 4243797)) (.fork (leaf 140204578791547) (leaf 4473299)))) (.fork (.fork (.fork (leaf 70926889607277) (leaf 688339999733882083300511727622)) (.fork (leaf 124808731320451) (leaf 65428391780451))) (.fork (.fork (leaf 50467438656) (leaf 116008879808643)) (.fork (leaf 452637237995) (leaf 134702322327605))))) (.fork (.fork (.fork (.fork (leaf 69825498701903) (leaf 4972590)) (.fork (leaf 4407687) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 467671458581) (leaf 26941189365801)) (.fork (leaf 70926084087873) (leaf 119311039013063)))) (.fork (.fork (.fork (leaf 62129722662957) (leaf 460154348287)) (.fork (leaf 138001528610971) (leaf 4292961))) (.fork (.fork (leaf 679) (leaf 96216999387271)) (.fork (leaf 475188568873) (leaf 4465183)))))) (.fork (.fork (.fork (.fork (.fork (leaf 945862961526514563876414799934) (leaf 118210990497927)) (.fork (leaf 53689057392) (leaf 455858856691))) (.fork (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169)) (.fork (leaf 66524816023605) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (leaf 57596769) (leaf 4342045)) (.fork (leaf 16476112489837125755) (leaf 56695539))) (.fork (.fork (leaf 4292929) (leaf 4309289)) (.fork (leaf 137997233135739) (leaf 52232641470487))))) (.fork (.fork (.fork (.fork (leaf 4555259) (leaf 1158785629216065251710269030484)) (.fork (leaf 4391293) (leaf 42280214599))) (.fork (.fork (leaf 4440541) (leaf 92919001391241)) (.fork (leaf 67627683438643) (leaf 1025081454921766890906921844766)))) (.fork (.fork (.fork (leaf 4374811) (leaf 16223858129850556443)) (.fork (leaf 138004750229731) (leaf 4522393))) (.fork (.fork (leaf 140200686117023) (leaf 931005867666333557035696324664)) (.fork (leaf 127004935774343) (.fork (leaf 478275953455) (leaf 7147429601283)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578824415) (leaf 70927023743041)) (.fork (leaf 55974555) (leaf 101717107974297))) (.fork (.fork (leaf 43891023967) (leaf 57809787)) (.fork (leaf 39058595863) (leaf 762606125262424593148619816980)))) (.fork (.fork (.fork (leaf 78624276406403) (leaf 466060649233)) (.fork (leaf 1109252612881106658073752371264) (leaf 881482221023039860632889884708))) (.fork (.fork (leaf 55531042054213) (leaf 133605898084451)) (.fork (leaf 990405230067978467210733617168) (leaf 451026428647))))) (.fork (.fork (.fork (.fork (leaf 95110776053797) (leaf 4473337)) (.fork (leaf 1049828770395719859609753681960) (leaf 58384753))) (.fork (.fork (leaf 4407723) (leaf 841863304062557166928214507588)) (.fork (leaf 139105067032699) (leaf 119311441764563)))) (.fork (.fork (.fork (leaf 4358523) (leaf 65427989127267)) (.fork (leaf 50064736314) (leaf 4588003))) (.fork (.fork (leaf 4276489) (leaf 53332690001999)) (.fork (leaf 40266702889) (leaf 4374837)))))) (.fork (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 911196409186092210183895384112)) (.fork (leaf 112705378295821) (leaf 57072417))) (.fork (.fork (leaf 66526963769429) (leaf 70926621089889)) (.fork (leaf 136904835670185) (leaf 88520954912905)))) (.fork (.fork (.fork (leaf 56154801) (leaf 443375084243)) (.fork (leaf 62127843434573) (leaf 57990033))) (.fork (.fork (leaf 4489645) (leaf 1257824460501553204927940493436)) (.fork (leaf 61027123585067) (leaf 4522453))))) (.fork (.fork (.fork (.fork (leaf 66528037642341) (leaf 53286355050)) (.fork (leaf 118209782145159) (leaf 55630449))) (.fork (.fork (leaf 1084509830141125496230477217846) (leaf 66524279136309)) (.fork (leaf 1138976170440675999679115264076) (leaf 4243829)))) (.fork (.fork (.fork (leaf 97318390276241) (leaf 67626072694811)) (.fork (leaf 1267728283084220674327277469824) (leaf 119311307448473))) (.fork (.fork (leaf 4243741) (leaf 61029808201775)) (.fork (leaf 4211019) (.fork (leaf 14844950634499) (leaf 127008827564131))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 447939044063) (leaf 4227369)) (.fork (leaf 4325753) (leaf 103915728511021))) (.fork (.fork (leaf 4440571) (leaf 4358445)) (.fork (leaf 4292989) (leaf 4555237)))) (.fork (.fork (.fork (leaf 454113813233) (leaf 42334217674757)) (.fork (leaf 625) (leaf 767577834835439091427274276902))) (.fork (.fork (leaf 92919001325703) (leaf 130306155323469)) (.fork (leaf 67627817787491) (leaf 62126769446957))))) (.fork (.fork (.fork (.fork (leaf 136903762043093) (leaf 4424089)) (.fork (leaf 461630923525) (leaf 445120127705))) (.fork (.fork (leaf 53331750395921) (leaf 58219437)) (.fork (leaf 70927023808609) (leaf 136904835915945)))) (.fork (.fork (.fork (leaf 457335431929) (leaf 4571575)) (.fork (leaf 649) (leaf 4374841))) (.fork (.fork (leaf 30239724216359) (leaf 827006209981051255601953849414)) (.fork (leaf 139104664461493) (leaf 577)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4407755)) (.fork (leaf 56875785) (leaf 1109271653573455062323789299776))) (.fork (.fork (leaf 64328745918563) (leaf 46734412161093)) (.fork (leaf 133606435217507) (leaf 990414902064898750246649167888)))) (.fork (.fork (.fork (leaf 55040553) (leaf 4358443)) (.fork (leaf 137996964618331) (leaf 1049843277800703140339202981928))) (.fork (.fork (leaf 58384737) (leaf 4342101)) (.fork (leaf 138005018534011) (leaf 97318389293101))))) (.fork (.fork (.fork (.fork (leaf 125908377215173) (leaf 65427854876743)) (.fork (leaf 23641312026627) (leaf 4440501))) (.fork (.fork (leaf 4260209) (leaf 112707257475149)) (.fork (leaf 88521357615247) (leaf 57219891)))) (.fork (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 62125695688749)) (.fork (leaf 128107668906183) (leaf 1208304440598833875863278780520))) (.fork (.fork (leaf 1010224360840251973481320742936) (leaf 106115557138605)) (.fork (leaf 4366867) (.fork (leaf 46173003905) (leaf 124806046703747)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 58039191) (leaf 4268551)) (.fork (leaf 66528037642313) (leaf 643))) (.fork (.fork (leaf 140202699514015) (leaf 54429248413699)) (.fork (leaf 4440525) (leaf 69827109511223)))) (.fork (.fork (.fork (leaf 138005287166179) (leaf 57629541)) (.fork (leaf 53332555702301) (leaf 99509896421429))) (.fork (.fork (leaf 4506057) (leaf 464584073995)) (.fork (leaf 29139004465157) (leaf 47380054034))))) (.fork (.fork (.fork (.fork (leaf 4374849) (leaf 125909316690019)) (.fork (leaf 54843921) (leaf 737863646672391243276268879882))) (.fork (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522)) (.fork (leaf 58384705) (leaf 141304224768237)))) (.fork (.fork (.fork (leaf 34637770743847) (leaf 1158785629363652716749034913876)) (.fork (leaf 70927023824991) (leaf 62129454243913))) (.fork (.fork (leaf 118207768879239) (leaf 633)) (.fork (leaf 110512261243017) (.fork (leaf 112713163448397) (leaf 66528305913909))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57432909) (leaf 4276569)) (.fork (leaf 99517815234611) (leaf 119311441666201))) (.fork (.fork (leaf 89619258433539) (leaf 51129505521691)) (.fork (leaf 1129071441495734758279226654792) (leaf 62129856897071)))) (.fork (.fork (.fork (leaf 56515293) (leaf 54499815)) (.fork (leaf 931005867666333557036501762104) (leaf 127005338427527))) (.fork (.fork (leaf 7129) (leaf 70926889590881)) (.fork (leaf 85218258296859) (leaf 48933166964745))))) (.fork (.fork (.fork (.fork (leaf 136904835899561) (leaf 106115288703129)) (.fork (leaf 33538661785629) (leaf 473711993635))) (.fork (.fork (leaf 103916265447477) (leaf 138003542139035)) (.fork (leaf 56924943) (leaf 4489665)))) (.fork (.fork (.fork (leaf 49259331630) (leaf 55531042086981)) (.fork (leaf 4407779) (leaf 4456849))) (.fork (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)) (.fork (leaf 4555257) (.fork (leaf 4473257) (leaf 58384767))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [984185451792022408108281874,212692057483930019773614647058216423446,3961659608259595000986059673641,127596536630518583344,8451416384296690532723298358,559878120757257931113495510918467670,212692057335377215059296949878408515673,147384471652,109803245669,122368679916897112173,8313575523995877288760840311,36775956600,38386765945,38923702394,40534511739,43219193980,44830003325,45366939774,49125494911,51273240704,51810177153,52884050050,53420986499,53957922948,54494859397,55568732294,56105668743,56642605192,57179541641,57716478090,58253414539,59327287436,59864223885,62548906126,66307461263,66844397712,68992143505,7933077041267435314578821267,1901354979477,1907260625046,127989809984170758296,15624128417435811,15575371702440100,1038482444534174224814247,303476245283290184458277064,120541450446,120540664016,122688147666,146312696019,150605435093,148996395222,146312433879,147384996056,149531693273,281811264703101614960239757234191732954,34482156471225555627140485267067101,114098213086,121467608145554378981,281815159004974887521045105129060307175,244597424051107799771622916636940865769,252573684006177816238196290913606439146,8153984033592630577723019501,4482700129461215894136961126892461297903,281815158975264327168581929053797486834,150606221556,1840079802613,8315993375545137908655853817,15324652449206536,1797660381451,15320253865824524,37808897559263344393583656522289424,1031704150026294503215379,145237709079,311057201673539447808240220712296157465,150605697306,126769088193474859292,567164715057864448183450861143331103,1846523040032,1852427899170,1834710438179,15223485031092526,25151980588367353846827924534792495,14634074856263984,145239019826,281811021314183953288591506789509632307,337644682622688423273093138116352282932,121467801659600867637,15421421283807543,148459786557,123125328636371276094,15131114779873599,126764729727234609474,4721985020816235739213540194724495855944,3268289863133344097525284802889,70581075010332554258768285503822,1051739546661867618931026,567179788214572678761046820105851226,147386044763,3693336544184602973,4615343940339763719919879950686,128386170882996212065,15025548778312035,199394179373058743697148950166381138290,233962301555045857633859777429498761588,148458738037,114098475382,147386438007,311059716959742275538589418610991174011,122296565148254540157,135573836159,127161046494980149633,1051739115552189626388866,8615850366254026133736362371,8398524109233535368553402756,8345329897430965788102201733,8015285767888661174575796614,126372767029025149319,8371927150906203168004215176,8068479389395420396321345929,8121673306050084797419721098,8148270264377416997968908683,27585295333006009325259093646643596,305740289611161949215212099532488085902,38682441475266792854423040603865357403099544,1051738754028333201691048,15672140537237929,128386126751916298667,8451413137669663191098036654,45110495644783211040979675639321008,90989004122520579011121121537226811674958311461298,1041729071504341245628855,121503834854666342841,126764681347112178106,123918058929422537148,2003742097826665201880670036959400759300541,8451413137669733559842214334,121936281575574475199,127161042247548441024,3367337155829698736964179202497,90989004122520579011160741663113041916900956967362,297762730957926503398663511738413781453,69235813985132034476676201386447,20402606547,1870148243924,41945271053836209382297112546185686,15122317612913111,69235813985132070505473220350425,70581075010332608579074835452381,225985960004830868458990729612585734622,15623750214062561,145237971435,120674974606304743917,69235813991036703948119510979058,170730656243,140939792884,4736615763168766612058005986942802563574,4692738435204877347167925724912848835063,120540926456,38052217102712429733446032191787513,14730843690865146,36347989611633514874268630997832188,694490972544521805595684145138957775415950653235401215]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 3116608463199324659393343850395624783803133417287876326681246655739323923638135444614729345270950901071534485331135348558727966650194798110484615197546252512042003810103912574185278852741338430327106076610541498192024011913459639718951370179014804665157636862028288106512162144562878164453810016698582220749625435174272701676664010350534958540631911729166490976624646766828578589214749883866341729662586323754834619222963305291184095215808692771104299030789199808548158025867901204777195891404254960104646693361383776522455210366888700907571064129891105830142306503120746601435884543719902287660938993117608085753386481911878634490447451648882448167688297177599628200715933019794232131755929175065302956629215794837241311305691709190211714368631234991915466494381988136743608060103077686338314828545711354392285858201648130515763838996174289934156576473080035100799132179721647842603360628561821800117506604848165182734155103825607132059857601262850433107691328962605932753285206347628719154035817550642443916945015897882605136412181828320177184002713048455037418133939453375632270008155050097488662596803594485937805083990261056819384918882988966934430929822117656235917581770828561430226133513564475996569498990683880111538491337172383687787073457101914449062374081018229036339823362541472847149685060487662466323368312550630354057158727276353038262221844602118917122578881008763140233176196136544103915683599750624666034456148342780690928736590687690552411299109938853499079893223118229143121134481094644002983666057491653087398629701525815711641077015545357288839218207212733623694993400682737768905089584167790662170644848533523436525212660199153786222068244939154189978878245562492503858874425519464568511581151365103661941382670672986669427372347509571137096354627498011265625724831817158712198518747821182719942656440732305980637728166106477112111952528309696352489103434878862079129454188839897527099001169435939726911789206894356060281584045002048437113016075687536511419612519797563577469341011391151440375357253608297333000440322298247179024611667813915893563052916289365671066973980159434048716380638641668981411864777651754434936377764618620721535230806591668249829599603434049151515863275073119023381411680623188185759764776364642510551576378163325065407710135247333476273988349019611905836008742338680862744127140024873696261122729711546676785615831686845435356780927238682444164279120928906004947310573939924485114720158038764157131979542416659929496730785512183272059740084760721515394362463492017734030322608180762412724339198034018347645869309883907053028720319190397875210965552176335633120420774778315880864059295888045786601218619145244543527493552720663390532645697282541735426399066569490272413852487955327753875772304567859014667419969486307018344773291444112200623145062355181553467145803364853411062259486713589400262445301840630044200559119219210625189003919458557812038146817408585584063378609460201381093732406920682300949166388740307144690969347397863486834241699991750748103298941867454659022857269795869799335583324461350985193596421281602400373227401423682491814364877518058478166555211171921865045447996575787633749807190710132573416121559575129936558776832172248616388466055790232875855328021442290392439802045928245035295470372829915265629712951928442638382722487359042420600584845542133102924977357804112452280078919095393632167046366398187602446267913653353641636364036427090793101029103333412803446892963422907487953929192192553086348039134305893070201689691190590906685320319556764475114639546501989360601258)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [694490972544521808254545784900862554632043718821810688,219333248337025400654317630065960129027,69235815202176403069772645077509,69235818830280045900932190638600,147387617812,43893531317140859200334999466349078,281815078043705989663732045959830704667,121900248380509000221,4736713942984869075854294350433337348638,4446932103659464068746516369952,76006292801014731719675900597689718104484476097059,25962682735907564155162430087795241,46710264362,148457951789,1038482426519775446143546,36347989618887512621907166960292412,244597423575720690355786573903255999038,24015571421208787734643801228251714,1785849221710,576495316749756603471949587488772689,1845984662120,1038482372476579113144937,1845986103915,1857798705772,3070233959825051595828613550701,140938351214,42269611266746657269405941041074800,14808364562631199524194012085828302203164725876,271180036934751020713509114522490376822,244597423456874819511891398246761239159,1031694024579704590013050,37808897559263787151593374316860028,30506536735829361033118341839622783,66770437136133401640954413290112,87698662417539290579647238662725874018695396102791,244597423595527730689330853911855600264,30506011840789485154589468643824267,64987088914678026340640730747535,3070233959825051595828614075024,8451637450077511537241461396,14836409692426901,8207659807779973084289296443001086775107261081,8207659807780135383183833690955486638293357213,4833217762395335503453115126431,4991683760158820886944415486624,25151445798269497118827035401327266,128386078372599272102,36946603957009910597696744397998973515829930,66819355034349912225277164982969,20976115662912253240656703797928281844101552094060843721,283144549279841255679351079270186554072,9833197860365142662722582444608522269206364668666198790881,124314375698778886884,147385455333,120541909734,281811264752620426343080500554430124777,4338039321449963725856814863082,4337971620718603565688125330155,123918058931033346800,36348613544293647100473241506714354,303467979844908465599124215,69235813991036703948121926898424,8451637449356935600889205497,38682441475266792854423040459743572257477370,4437010450196026847613479064315,4199311454362698736779508880124,2931588308253025844315112641278,27585869709377320450984302746440449,30506536735829361033118351235912450,37970849813664483375029323816407812,25962603507745049944881226211824389,37971156855437289494456716139041542,34400759437766595860423767918646023,244597424051106592026448963721682653960,36348603640773775629367404450026249,36347989618887069809970804555551498,24015403004543931401038843736167179,38433018487753313394195782588405443281425164,36348613544294975356118540873143054,25962752096817538778953089885311759,36348613544294089912409603643020048,147559967345088445418711492992441455384,25962742118342495460176383590798105,3961659608259324778411347677978,2614616411533125878225601499931,4516285764802221305012859179804,321692972949234104031969997296585806621,241938643055705769422529402674851746590,3307908780684086572792720855839,3307908780684086572792722690848,236621000826574076888484617188686304034,3248480404358026903089244672803,5070913132336882697309109883684,5070913132041662716939237069605,5070913132336810622118589895462,3307908780684086572791647114023,3723869935610413541557664486184,3367337155829698736967937299241,4991683760158784831759117456170,4991683760158820886948710454059,3070166259093691435659924542252,288462110706147077643479683010251002669,3723878398533908756920509666095,4516285765982939033117443494704,4516266421989107470946063881009,4654951975344502349295367426866,4635142517454610866992379990835,4635142516864261006841076126516,4991675297235325671585865274165,4635142517454556817199781778230,247256204075952750948333933133501698871,3723878398533872701730916668216,4338039321449963725853593113401,4338039320564501984921908876090,4338039321449963725856814338875,3406956072347351475513652417340,2852291226636452418628463629117,4833208089955706870690890388286,3961620920271913868842934473536,3961659608259595000986596676417,3961659605898141536976525071170,3367337155829644687171580990275,27585315112239720600590357585597252,11107018054345552226680508951688139331301643079,10883961594388411895531333902915021234911187785,8041882135920183016419332938,14735242274247499,1810548298572,1834173502285,1869611307854,1881960846159,1894310384464,44461379309302662587322272380752721,45434994447018386152554990564086610,42999599746691952033254819246707539,42837340469862738669863241236419412,4736716620114328340358944851130610750293,342953480047288922475410613373931754326,352258076017783333585737262795894166359,348270392030428585967025841615053132632,578212002633638396551788109022761817,42513000181990477314493308056507226,578212081861802091551879200240178011,350930876540270651635100593584320811868,42837697076396882880950791602770781,42513178522738456154167635582194526,43486734183713736334517103643923295,38803245693227757678421519636638503999542112,2874872264247390952104575085562689161171809,2853094192764450890442919110687055995638626,2918428407213271075427887035313955492238179,4736724327786593931330864671223300690788,350936555694264008684753275828303762277,146312958822,44217990394058842542234905365320552,44218069622222537542325996582736746,44218049870799285927118155486925676,44218168734806821381909232891007854,139865723759,139865789296,139865985905,139866051442,346276550036751212157670131024632615796,2836760639152245844196677129530331121488758,42269433000960491897992718200411000,42269690494910352269497032258491258,42269789607494636109080268566762364,138791064445,138791326590,138792244095,138790015872,138790278017,138791588738,138791981955,138792113028,138793423749,41944914447302065171209562179834759,343623854507069263137482427995545342857,343625801717446971383782336996761867147,145238627212,145238889357,145239282574,43893095480028267547037878207058832,43893333193531506056603218662593426,43893650181148394655126076870431636,150606680981,142549750678,142551585687,142551323544,43080907650892724086363831092515738,43081085991640702926038158618203036,144159576989,144160363422,356910374003030539140900587506875372448,43567507215594198805125342282716066,43567685481380364176538565123380132,43567764709544059176629656340796326,356912402521302773063167725355582362536,147386373033,147387093930,44542132587345121000604190248211372,148460835757,44867027501375695995801217406473135,44867086978116139380684467528078257,148998230962,148998493107,45029286778204909359192795416761269,45029366006368604359283886634177462,45029346254945352744076045538366392,45029465118952888198867122942448570,140937302971,140939400124,140939924413,140940972990,42594209048568778996280188279067584,348940766490208926629097656236666721218,142012093379,142014452676,42918648374063510722972253082227654,4482841781572202090898263411151802995655,125503519517135868873,125539552712201343947,126296249811261002701,126332283006326477774,69235813992955435547764557419473,2496253717725042964111489724783168548748842951087059,124314472455802131412,558093268712135992523297119877665750,127989809983096886231,8615846824533475458404848602,8615846824533484254498001883,8589250456465924819005477854,123125280256248845280,20317609429279804616348885200364273627894977852724057059,36843219267795729181776880734129774940722151,2512330503344625278579207963625221851433171329061865,554523564621892117937061686239761387,554523564621893003380777224298435565,2512330770953567660946685669307396040901284449063919,2528407556573149975414403908149449343585612827038705,124710789224084607986,125539504332078912500,4586521565243464228630873813984763253751,125503519518209741816,125539552713275216889,4601143073207005451210001295472451392508,4586521565253371375722615702271308927999]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 160548608019762278982025283075534763762315174233965604746863737729901286802022773303869366526245067004465575109837289047884938849774150119760399707900340560674634934153433242528774459292082392707448757340260776952967560352532622492313545770818963627736798725640741647280626458890553410180474309483812415795082081907289277230097304075371813210972096456320121655130740670508061817348218562277980532875918068675226092873196852310994441580070273738646906855846833687214537418218677235945938841193343034135404120634375319650392913442905543746987750893965358590147530445487796153583180309739708627124178028021227897775205806704737003833202391014402091278195295256506362715832691514594764201836515595873400658905955943782367904010311143166870023655590018800730884773530628553741218975460649466660924499449164375488696217710938616106575884260966625335445737406847725340319191298771933748858584832502144520521795927783326948319802856550173577841703513025441965810168643416233858315393089039127692194930836866296252065119576733494982794248442147317815571942067147311414924994265939878428297375799053859601843460029398369565259907860756694928357057887642251838243844333617803752977520687147172643566860612046920656999737215409595046631700503395744517468983614380297663769444138791314082360966335075033110408210890264570085920639149610817831360554158569337641852273842532996059511603252834468850771600261329514334155316624867721252594834836269664673404570886713568139250646951705557227504231724755397575088184788032977132013208537084452188129449478493317344713377312355247720766096538530972990969820616209079673418652797390857016484386337346635479925333746316067050114305059824797643622775222778309098710651661378884303075025736095544231355131777450664787899721257060770033373628229264276907484449353098829563416605722321722158484609536598237288034082883670032126515196255909371636913267548796836589075098739839659349367911741175873192876584650104407440273379402065344407246682766428463120911077175701550702614971926215857210967258184008684112087469926086908385365042088188283161703979828471029433410456697498856517013839812129171637158417605317189212118642480125543783535001596442284775791436846834597467007197944635811574944715811252841670959548989707458880661779538033846078162168376494162781531488795695376431564868178872252295989609987324215854733200344466935259953435857363631506326188750063633526695591503378222778385707632381059365736551498530238252805730582496898721077294865089689423948850163772378127770396698910624720549149794183435744032073877745446411244947718565917752496503827681917959724520232661344714021979600410938376061630149674340882331226410587114391671178100561891062329442902328278391057740536983217572698946660322398866207443907967794916000775170801166421778107355080726715686536174987446689316685254075491941067679284506397638945968337567816251188919548887624194798232720086568621993392981153738651831796225906719120042096758301423581019483187560113001587216349811723438552690215097861390272139351615130828135122955282721588112491815893042244155226013317961735330340535139800349224536978207767101610318886472536090337339847439297262677035327736844416566177616894013495613844744584652020529556732294602689451838252191373764233818603162526194786255371580230588619723507519821830072459109111343539349813100878740196682463491656230121296898734145849398897292707133074380124772567624202841419256840741949051376609811998574676312763844305782631230895037437023901181284523143994381239792336774626777232678835939731687035756207462194497748447504496735581549981847645824889417505022415457951218097977652986239385571145310901663070064324481584214814520779326838711464392056368777637737423652591051934543987876890942040254373155704704502253701411934476735618013543991695889314427404628652240819545844375251688223211099929620046641864936831595184203713966130301440280709744130551713544)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [8424816474508384708024341506,127125013299914675204,127989761602974454789,95115090102024036754989904281837518950052066236749683217373926124524553,8533633080181671171888518155,432609961481712749370447911844392537239576492184071672728991344720849585959173869376531,66314175143901789397270967456792,66314182397456707098240155227162,120674974607915553820,4451598676104722037035680516110096110623,8100778310805555430850565154,4453598765664926688139461968050586981412,4480842665706300445919923415261466694694,298786750894781312776087301023970678516867601450,3049092192575986951805936803254530428998700,2967424424514961720574726897470906058249263,2989202495997901782236382872346539223782450,3010980567480841843898038847222172389315637,3021869603222311874728866834659988972082232,2836714115847855007815440174424582463853627,2809486209582196781402291442064046928860221,1796777971756205066891312161756930212205631,27422946894268903300566948704785473,304413576891686011279253352534727824452,34401264526975211570229864595395654,34401264526975211570229864594412616,281815159004980933183323050757121479754,34401264523347696187571036261454923,34400789154372610601545474997752909,38782482959815263049639263740990543,36348613544294975410179333151954001,25962128096456232452716146101064787,25962752021863695240988312292725845,25962752021863695186934120842269783,25962752021862809743218582783792217,22554891218279445370613413905011803,38620203875945421084130078857466973,3149471794041146863020470637662,26773998937976510772478590708946015,21905457970150020451226353882207329,21905774882800077508576728058008675,34401254644007079032566122948039782,20203310429922295510724108389651568,220661827365028850651958753277446886514,271180036934749811787599425701745005685,2983762629694529639861422054052716298441847,3049100169323353699370675084865398802060409,348271771372936963457483504523099313275,38803229741518084215638617454737763683701885,2967429076082324593615180072895991424291968,2967432401262328468139465179081774431310979,346278578495595070196581451335937365126,2836744687442572381413774947629590805648521,343619473387689757902320179812118107276,343620122504025238450773837215376675983,352924069358184169012646829234080519317,356911753345538916631358250414921553048,348937034487164901942389065456498054302,351594841362399253139743022173800174753,2880300830408452504737086897380857136714916,212681753306747125441132805437084669096,90989004122527890414204376580424069034048866063530,1132582020774673485057561870645615002916012,10348705592681020824292353846383171006001583278,1051739150345100409541809,1050918240641103760443818902854435432830131,34400878286055439148925267734697140,8207632574555659469516999989277182159923975352,659893331653958006471979160826178525357322985371863069931754394810,69909253375505328485190044751037,8533844406189608695457748159,69691375927705657841269740213441,362234264541587750314951799998160934083,8207183557138646914501285060,4391781955832163595749869744951503459528,1807661689774316348168214275873845123880139,233962301515400343419901837545875281103,1051738321682768973370584,69451851455214804730135746548955,8615833542823685997053449445,4269898485917488359,4601143073207005451210001302069521159404,69909257002875334939249959605486,8615847119681389467405227247,317876188716927786579346616863273541070505809136,244597423605440923148112684264401114355,317876058045839865010221306329915910777189340404,308643179329031394618292318006298218475689186549,34401432883192891425335827228759287,281816538684202956582497904731472631032,1051739150345117590459642,8534839054684247048303482110,4736713131391332170481079675160967386367,104664517549140846507665607831056818354871584518591917190354178,346273872907291947653019630327359214852,168648703903226401214233069777703890740861247333138075587845,1017796322570415817121887926671541647163846713623549190,8533626586927744031986619655,34481918767396380456047135513384200,985574056089770304439594369315493324264717,5358034213089756912205003691278,8163058316718297840106513367656345928785990936,168599678996714888839719106180524835209807499381795501217049,168648703903226401214233069777634562471883807193856200512796,4391782442619897603703216143368710100253,70580908382810644895949970019616,20718694437396383987884627192060602430696065752360916259,4722649634814009722271933780220228703525,1048517509072986083398950,559878120758468183801602772959040812,359576782283967649014792691971842217262,298786750894781799593531869921193022049281185071,212686864563100137711684613937781183792,90302867973502658497395399657188888725455703212713670313545006285493558,559878120776602071095822210579633463,29858083918074505915017220169569592,297767842768886324823196557418796848441,32453598597003619623325372789298490,8207176769799798247726585147,162052959838265000531705310262532193951332410716890424841534,8425041082045989695397926207,565394975812547989158280073147684162,3010980567156293577258751758876491555902788,8424816769656296485252339013,8478009210553350222332925256,2945651004599384541626406700688271872791881,244597423605431251003181535152852735307,70581019603985004606715928286544,1041729107541934894617937,4736716620163874957330856627724289185107,69909257002875335211928843457878,69691379555961108270352457864536,2464386533532305848337957360035328408707571630740827,38803245693227757678421519348375142498997596,38803245693227757678420338630653635521320286,244597423456874818921181256715626517855,244597423605431251003181548347797771616,69909253375505382526183864833379,4446978044907077190044716045668,233962301515400343419901837537016911206,27585225986601521151303505958016359,4736716620114328340358944851128463037802,2529427459355003072871142133728968144494813825045870,8533844848983537250785596784,36348613544293647100473243922863475,36348613544294089912407404619765108,225978901399467791160198382917081765237,38803245692984348953718776250015560152552825,578212478032840907416926284342531450,38803245692984348953718776105847593370555773,4736724327756878534389210805982197093761,2967432401262328474184094277154920304842114,5476859528357219325319462524291,570911811031785120832488057880515974,317876188718921790901635134230400532851012310408,3169280043742926342063968490890,570911751599765191739505286534174093,343615903852027070285589506895770359183,317868653633804803570082687012907479300544927124,70581019603985004606720223253911,32534807470836656922542327879439768,346276549967455585358185401227994863002,213353750458259624867289424996598158747,35340325066742077302880592124989790138769482068415160969949552767923033510,2571157996416705850811686707949459252914671842661801,2836760639152245844195496249663844395685290,244597423595527730689204753122289227180,343615903852027070285589522295644034478,36347989610424589072672802137445807,4736714105253993813023297030399788979632,196734100451948944288804873913742071218,2836760638908837119493196089317221006218677,1393934830928694497194470562658971675923896,38803229740544459223974146615461553366275513,281815159004980933183323050761953777082,24665990914442893041162545829457291687306368444,111085747517962432178375463102555456231118549840726582411826621,1132588002300674329054436320607958309672385,38803182552382542878616891758654970504025538,38803229741518044597930287319503132826179011,550774309668449984940700500914705861,300704261041003239255646219454236814948515812806,9634907500484796991928062791745024442418075082,298776765779934936625173382496860678180902180302,120309333018770789116161411038318925265,212684349544316538607043684842809103826,25962445012733952466680137309918675,985574720703768204152118810611526589093332,536106195756114299248672129610257878,1048517509090578805069271,4736713943064097238368702820807143462361,6099006440086481339369952391717521081408664868780317060050411765142089027917290,359574915797101804759550279690024588779,39021692952777294184190608540784121455880329592626059101923713639411864230055893228200117868911209664680890164610170531956392355632637,95624093551958927082592724724842867850984134685255407371687423]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 196461082271000136375193633526058031167819798220483485284526302850780568808938827724666140613585661786745396678941236485928847386615245409758390503011609596978012582970792611171808660858713952911924330331604542163044533989814675350289250666182318827045292127630481547225181200828289914861706251068549845015967928905010206002307467628406239589992405371222387216903249613074929655153037945308600493705089478755970235021696494316877236281776966893425599444485994770261991200960414893807418496518024251578857291211841383838025710841752862243683338634492729456025299642258723072643497350627316638304319847096595629669684143461279310971198055129381599231157267848222209322885562179985750155526229689326339593480979216994307043674879197773787446251884130450416671782464191468259206612327520302245639719497855686704317385568725457445849219395470633432280126284386600986813916224472473158179153579477796517647663157082453421461526066995502530858870020968886112820875338221382253739699042048206247033098331628775139618451885164237280408513513557792109692995957378699122937748399981291666943565546975850465389101571688205286895195729178328305189805036092708466835406221450570184106812356228026986646788304679055803257344586189416255375734290935198644994932951802625705292953573499336747968345890686411051754261624522192696348871060006647444695641089120669444458672340379343712463204406043353717231787359002889481122242512252747801127843856066299445010914010481215687132102968967872125027000698520455920486592216119621846200920391676228319228415848085849169799185812836896433464667557233904358854739355919860262303955602874620108569710780839814838535379132562867634054120061279478593472632057047265091460418383303839890122051056018863386243580783136894698572993811711252530243302053050607044735873280606111613066114525826538269481235322919357463334290910993066727460158127389611692134323568381286328221560432233121270939877488311630933152478292403013063688315551131893289451968388644094937530579082310604825832214265833721913806891139622823704199237224596214508411458959928504445576901034729279343818407970983787162688713089334305988533377823775701474042661577191257095500072327448144371372815259139060423719553130240807451970994717000740786327492953279216596566692572863124350362597294050560406629680315111658142474493444464079874886113068127305918601994437739458674277866439844746672420122735075550278041669222953430626564369799981217299105387401404542206603171979343129312355504125993937707795168091847772013587342499320640038994021177456113818997153188863917243253554227760243099349286614729289849532248143234037422205405866552679018359225360169261108062180487832449279185234767453920677799851023619596925999615431210118974428854901973919888024130080322730424312525105985999050744306331384058876490190780648962032143008777794841282952144604954032422826296559396181587559942559895276404013971441631881375873421728444776826562712407087805557374573822109312831757420753502123124641198951340082181300657615010698623466674366092844015042877793082564401439037552349064848149086244830061959324247445337709811417236983670726650615181719348148353589719017285554260969444472964620307146301973607863461215999951438185107296093798990494510120037123091610613579130100733043980017634585989983442346017173229136118257380442072965053247167006406723304533429513500570259101173083856736099888541364083974922294807756283520966758717452165743025493160664688284124468930915863443807808499245636860094648335220935161729921517778169855949496312950666275462683712441318275839035694)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [313862054662939795986257278021062068255519806986,25962128087993308903481781278217843,362234994718233369408034506071582578293,4199311454657918706149969073784,36707063115356642654196238533494028869146233,359572968685790736892893469039371949691,35536663516926800410136914683991676,3021869602897763608088399082635996689438334,4446893415671782936603391170182,32453885830527166342785341260568199,8589250751613829999698679433,44785472014006607518269223495276170,1116259766574156645925448373021977866409615,1050918240397665323968698072262045245642385,568949567130793450269223302164747922,4635142517454592852593870509720,340303219753805026233746098441768310426,34400957517845468795921689612588700,348932328978089941913235714821726017183,6106192650954706691718751085419825911500346727732819891875,359574915797112685091926811352596944557,4516256749549478838175248717486,8609073221353524300836939224334804692538496687,2836710126865199154669524838850506661435056,34400957528725801172453352184944305,1116259765843900762466087798420162444990133,8615833542823565050775148215,20721134342616278677441780594089106686848702525539980985,4736604647715057388942800685714453141179,8422398622869162047550101180,9590436695133930672463180956031398466312935103,123125231877737223872,78929697489089446493212785301772275419844631598787,2521395088601176248318687021396449200154801662072524,150118138693134245651774020264882423948813911637854687825487513606730202675994901482572624939871999708,212684349544309284904552044478621718239,1344005683174607397366517643077251173297582231593424663,744816313598568984784433071611821210301169657994329326160739128310265288476,8451637450077722649916708646,2836658285512980501242336083551006860056359,165382444094711983471235904734286423732674996338304071964459,24015403003335005581428613681813292,173086936721102477088211796243438059633017740785194110457649,69821924939773184323341166673804884527838508063329941186734924599117926370319402578111479049156147229971379215543969093426,281815159094112616011870430549858424629,69907498015659915682935819310904,115709613881,2183418504076092326793550591703039799826239,69235817621356081910089396623171,2341300877963929563551780847540345964533572,70580937397031036222988394534728,70580937397474190655024633321290,52822358959081711416576338152018824650653306643007098290616529445556449540124546904,271177440806128793928224904897704499033,69909257002873137187029310805850,38437497986424894810890470130629307457902428,2579496824882151822332796937250994256800562142025571,50304194205283608250286409417975838695172503677368591349144247427235995609752246121,69907498015659789353445418440565,1427333270139088012409233251116060234999889925875507173237626745,15658124946153593146794057113832563137512270607668910396007732376314507706867027583830912568451105676859272,2601955165045685457804814507034381954722926547219415497160651348731827414937007952067392373184818582707404480653714115096761680601118949873663]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1285946499141240882815356478497658256188423703286297327076015665192125954096406378399201040883331059579360385346829968088001617220895676249989104057434258419901453434307209828503683829501306979234354659421954974742814150226988887210946966416089471595801914494971479867260241713051994640174536331939229480524287675823474425432396824870938293424437570458157901589606256436996629483078108617425759253308830072537602330145819202228638161015832614793172829727632525294652223611814938092664693355466952237454928036287071937322388658771213731137672212383236503575758712637843681084677435479262627296142616702503546964598467306696233988077815749529706608315070747114742523434790242850061098041504366342040686946969458729919702423287109802968065329584703121436476856269216591087913781876138942117698487097182931296215782437150857890853058167030177737194573524153571251204851120317401432170520477631191627665959283953092652703642810162931470331933755764373554323038888702835764560247727923508994919855649735012118711043308000993163940271379253132864950145223828535311563952524110842429811795908889260301067213962320809562592573104529047657369546781394279998543792992242022974287678470515619928231390326670991721623431147866237795600983205795918908775183715982651191247867545033104653779674489681923105530513835015818093225643612500622724386437352601948182599369280734951731827337112084226599480525933476971339263060877668442456842796175971890299761918074610588578080801066193235925562303183210959113113720231014586628225070324456608217676826771604411428725734532386672094116346590577870776639490386278628610782322069923667165289595912226801046893229517301494888477232088212314131191665905068893338462390078720187744552626608465315912745926634608033020170102377999289506935964981429408933581904027267812751848150860457557538178975791361004653020506129866304367111663481747312136336704812793906626807786812004685343699896023966219221377335975609639946081347692883492226991487883320627605682205188879470515072450002155990148343727725589283115296196028522053530437242245993366475830145318794563196448038213355548936536107418291401699382449873589889707866261430264195780296109510184196876275834744119759198160826075783151561768069546666123558606388147538095333490821909260679987246452167929141456955439734879926827935190940684416836517071801204754392920193331805470975676304874201987293701564689166314301948296816563071231784343275265841005471798045330580541918566959207608544070924289546766362105788424690017889876055359762997113800246960444020777194809352894823895326311568615547163837052188778464686505459609744768301867242623818191478360718229213480249170778045225165834462757361337364394189032037745577929124746483826665925199481353253078420877372519668907896337222868798025594829151652907722626745415690605562296678092322566589596596771788376247547728486372803494387255727550492279158623824680206092520103555753652794041073083401228159935584944636409978360307669293023946445254999230967885516299941447928)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [70580937397621764607614309734586,271177359656683338692977124710313367739,4732928873689237648125364887337464605200999735139665613503571681185730571701964193057254585727947552078350680465836643261616331104,427255987238057379377957888501664951537697385780513436295238361097901142739679055026534,93181925339508779498072262246904371580801842616692,11503467068347899070977799020589074489878012319489347656898936052087,4480842665627072283405659060075736701304,960866083157786908860118726081225886270143510274709883,13560244974684843428190358614485260698858672764759021033855,343615903852027069252409709181450131842,94768896387,34400957516636542976307060436867469,32453915545923812704590622852651406,567164715066326928920753265366276495,567164715075998335477670298763925904,32453915510864815857366645963200913,46935259019867238655368986547285178687449297208255998694060967028088707478,244597423605431251003613933502228601239,80553924677041616943078183348073366783196692958853518541101465,244597423605431251298635693903765215643,2003742094175692802175942867157240371255712,38432053344993552248673372393929582379538851,237857003309138595601289969549200392380384095749841582410089367735247397144540813084834795425470896,285804384960600704945160139231764879794,4736600849695190477954437376736152623549,1200343727941772671467634082155428746525711697241708994,889054835501189608576096919055490261534687640166078921,278528698444983048936386164960526919634233674670891431992698334159713117064290500365523408,29858083936209868948762554017290706,128285918017291921441741362632306432470,124842825506661605348747368238751090381610615136120952535457529360061555412521141109430744,300828434269080303355975084620122375972574992858,244597423605431246871092857040033716700,15239602722981152996684781457397078656179239579190896094042011274065764521253556099569,37451935249949212018399276176320704443750898,2513356829225651000943386245091162480459826290596342,126446508535,362234832528289651517136359332399618553,2579199288339713026758921670122583612676315926239741,136262178536884356192017247419268078078,3169205088866370713557492832767]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 65423430300639017542054496869908761023149542079321965705568487245466928956498173807733426108885747861426815821172477048482567798037991241989505072574503457138068751180772665209593458542194333420845570518569132505177616034515257265466912208596680326468900052070391614098842269625052428847794000745018790026754246616898927377072745502970208499982993005218219045885696030679946616331795086188807076828357769297084310648636924680207381980220888008164875751575389993251509043102485607360070585830192241490521081796038050593919768617614879405355053149124504546209929411900498428733199549560003593250428268156292398730786742933764566897814667732808105173529657348334952960567478096899153951897681683296761841537596643543511038531987516109074386942122987696837996776009198862471107300141723997780489487737494599433691665158680337781225004185879666450902819357566573620058886947743912898761013780792473508806138617837617232180276045262009727117136473173286511523513594804260378707158563749423388431351612528268538055901773033979559312097186364505332858945550660864745568754777736268929388471454572345633629539415248591429664412791728150411503195316909843501786801271766413896143955905216905226904035740481347349601363089895324067112638979913292440544439565748001889496182047132150044975426697601163237400575857561599865155439949516631056675660541200277846094343916411108072966855901475004455630787035553240328485455217680281136198035401176801618693023871078157924767815240571301827845889005621389203579685262369856014264250664129835113878466169478186149279580137922996300480877735578726020780140817012477604230182293651674284554046270588183962772230425344404404913984642820023373698521989712509579798827050376887475924230092681894313947921897699862596299830420487603686717670860620739317747281196213870754465356910774448221678903982427571531330021147042371460488548188599520212322733550854273497139931684903067304886994261869925785849730799117635025607903748009763348138983090160392281005600275813520416840342463386600217749832278312509364415315202096152336444848636057000042895880391234808314096207208949334032555310646156930591018875378582418417177590197420078070413932811457511753687634071931283995173010979782866243276142343442914407459557812668906157599507426625299310123339091038230247878941387353963952532578068795600175153834452717409070514687068126921277487572503782248573666249826691248499261371702781506387511154397377970327547629578065068146872735243369745221569179228187102152112553992867512356595919609748720498944387972960204245276238918811444932384913577315561366235148438319556757190582898078121124261923000503082095504596728920150668660970545342272050761373410952025275041628407177094137384157469551327761774458161393347078760239195198065315306482750946642570496227256993499456315809660888764411999988122188744725949175769062947008780644564498845946361610134690352394)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [4736712157835671195200899325692905658880,227087114043296522059937497680371105820960295363877572680913855526055722195462,120309333018770788968587458448642513418,4660840517936971705478263832781708597778,15659812962783526569066483245357588,8073828106687545720126447846500142990609881631,659898153056634926764460675364199457749967191645405302810138286625,572682221904299898749389324118137378,1875132595050519092884912725373166193855260996186866163747068879971781885060454954,57002667546956615654031781271778736907012788329029,38389434208265755800422722771203867621482982964124383930479611473440860973334920219580876813664676840733980516282435596531073288346524,2967430406040942752696154964602677319801757,571981209106621925976810837391809622207159670835101386273931914405911565565290137745784886917375664965257161621335464610995115,1372893310154442790287845176355575802054212074328061023638166446,314450011784518627689263670521628482577125657012913829413230270053549582287605632380118755769357913880803148495261825711377672396764978153,1942509658148895271090625782796223583610769997713212981100381889714518927032117826515982879108590115837,4497325372388872706717251202444108504063]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 9881214754658240939521805951587153293426008462154023439978839230339883174892440378695530008384028373113366675203898575938238705179544637272164228122606072843845776010910966741815336263811797895579988998747700261307447503085420584334002586663032378967161985367260952517673906345137799288647601395871422514946219728457823905078697230073995357374896449572313384155329968882565062144701459559850503703224216054420772470208213507435471968824862818168692100620552396007475810462807389421126376135409516947805388499286127762529199705313654236309856929522324022644534874071999250819266923631748703073006993370765238475536594590987068330973410225802467063046943710665130568212236809062828947429523749064609280070847454129143474876116792498812612740214866463723063502379151149614292236938004245092495175142301295205499224917958806211204588705109841679182702165456796696444902030059190882310562463835498928892095957007459320675331067750642247346980320823866066369606320565280876473325162281672835140311992680261379248895251227524862723400265026075701277900084160514042298279048025212198097841328359588102038225501364987635759222732272342489067156135176319027195586558322431885886818523000072174575865390720328454121972807652384953475885900657022124972623856869235729415904469796411259770342189867552780669389131725401805868931536856394472007466077851457766296671661451898752855973500259434322771174715240027462949625138030000975343012032814852129769735093418935731848346511788821416031761231589385303198271410071851956465707647349759261001573617741041059200762680035890871920758623817956608904763919093865648809904326866536327300757828399848540519264385851681724114245506883345096269187150496971652906172360211936855748794004047937108795593145435346446012684155857848904859620065671934901243451533879131818136767447513919453549204503489354127105116230186890949813802047353706317263273714739742465089293637239346056031143587011610531150611453550138771207821404525750935868531463762619718435513645762600608593183621052711972368077739620300763470089116429920305618341288397919867552142308014983091637414533116509286583339201927530927481476262003503702505023911843672564930479419350917060748481289840065429501228004962230757328055724374382341597613355301043595327825586988763657443299179212544660322713639057404484110930483144118071973901411219904053622501450416613072196154568222294728946059499960985179133923192662944653541652637699025505354197537487269687675706900871973594732347335131184211816140286439269201195012122383827487593853093888291101374992467620357013879518915550525262979066414963567533095840048554626110285305089930055153963204494027507120149977986322728921622621463998443008422058702387163814646922755159518984754212248601193408944529262770125834703049050460538133791320982595040564047846619340697308531880751330575477919078)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2221526136619016140598567471888444362071072,90989004122527889765097938574527782651182913264777,10973017555917626559757602897584115280761265291,4480842665567651161519960793686439206028,15482503024417960206233039301103410019524475044148091259721076199797561797662472248478,1200348478580134206750732940191470778057811047685758214,244597423536106608803632600721261075719,25962445012732919394957818661870899,34482453593764520980073876500716864,32453885830526723620927572768202086,25962752021862662169265993644678608,265862232723678548598811133839222775252,4736724327786591513478630894235364531669,2221488918235134162954126165290756512423382,69821924939773184323341166673804884527838508063329941186734924599117926370318956519648041751638070781044017780096881499607,8615837084598515163938790872,554506273035526762797588609878531546,367550121552175152984178522314863156700,2749643709685561103958167148714574402919901,70971833088608760804672317746182511532837378812463704031765022796367852911943074265151376457302811327521523175319132020194,559878120757253355600389289494289895,36483881088326772420108729667962233527574002,20317630254072461136057177241020150233931529844519181818,20712726760835758036354347613491634340219704587742977534,8478015999081340505758473727]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 2633030430247858733477333170599643810914867403997339869249663832569286090334183002378079530510528764872871359673859431116928464550413359865854620096716861722057919584918402870982564320356980592579297416525550031938628248450879013530973313414912952343162640498633345564154104708198837368976424671009147975805024112497533329480443255177100514261493339941249391288322608054515853224568400524291852417705810987088900230434100491315978879094972175292504695809729807682990003387059866404694212159737539373811455492820423533810155344407934685588874544536659551733746351554659583914858867587404845636768715324189383403870472326074683663126615742821900495768668501271979332598605987795448646127550133504925805734402012806720192236438754764662998993052009736404783387513077042897623431724812275911124123396969584078540410022165824696591651640595822489005761501978210342927819801760107881904406068716889400424655986424078013918632368385332767470778599292663429707260898764131493895538508587477915780822523880300693663456555837789245697375222892190796848029566366059241691649960409416721836472485625179324792005192866618740921551788724563347913456940931740967031968464015880462274323752387388806603138564309617268582654553068894683750546717893195828491327243121925884335438276380512099652090416454525899466679209420218918563791241439121005860224324816761523258356198345466941632488204980953480609437015058518474103353508755721747123595949534123352154699860842388260574178029234260512361521080762414308451336104606156727924677789332331796646445592916239989908468117672830866789394253301307501263823151348092744378795278223450625193786949466476022850506901260797615533692443415590230120297295594416250268245761495083880594185129864948152258822155202155125137362962232426146072866142048772697468413188642143442061081863792850072249983660742274349987865323368571575114518966240030985267879992493976515695294355021243827117209673348294847811738260109636315056358219428603397264632497767889414559789277492870362111585774237326959341780854687755063725257492880734164599913138942219632232596670212201782561328071799911143278166111495790586885680418166800995710999099611091275344153298628096136545872705954010432901712105242502739766316231996690422421645727966312134476303144729630306113442591711315295174822259617473078012947960277002330209199599866491208035780786970460288372126161271654401974317425899080000070081645587865506638753193371864959630501843418954067848904730502827544143382192719437076529944394603272649770232741886309983479608351889699452784650284369888130712850989599066089967420804612968759349255466244998990294965878435981847337251108501314369817131396590133293966839186053636694932232556583999688560145906369376390565598724750995523981576838763257525325696966899537785428984242128045282403971596318431794523757593546022705646556666398715592967576)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [4601143073355558255924246935057416068621,200602295933807877158779142698305857785722914381331,36348613619248818948144110744542740,29858083936209868984800147666279959,4736722380605930410362078749169836006937,34401264523347548613618440947867164,26611551490636024402067829471452701,249909548930010603202969160271988956703,32453915510862602248077800548441633,244597423605431251298833909461168725539,27585275504202649700521749582061093,3367343201196612512266693287463,27585077433796806905670514036088367,4736722380526687740442578940262826286643,317876188793358558665590423113121884988660686391,766338759793916995195297696270913834044454679795047994,2931567749430542671314674818619,90989004122527888791344183013264885447252287528512,218001829662727834747757170540064906817,367550365178822037176870511019734179394,24309140885626566414948164072607541318466510403,4736722380437556057614031569266182364740,572760915008339202055508137424526922,11676239053019425811550883239837289408629488655022701675628872004383064886385638632313127532577370002494143483739661945878535922679651917,162052959838264197606868201504797179191132640232088420589135,8424813521786187682050580048,3021876250660553196544978131095637688426065,71879655311373689605723226830089818405431337744958651060158580519741541591583346960458419535447050855604285410105433890386,70971833088608760804672317746182509543362300552167127168929051839928411495397155512993548573837666198904262195514460708435,307796251955655624610592909365736883765180735060,37572784662474458889622217725735091779247704,38312214258677607995443701296972292076445273,6242850098655195998223457387682293290419366504439945766515493564267553062526558,38803229741923663077021279180273104057441887,244597423605431251003613889513977847394,233962301564917945434038917310013939299,4736712157835671195938823138435496549988,27585315107403574456169878897958505,3169280052007283877461758484075,8523184196749656289470357207019032997811871757970930611983843853149195923907950996218102256247087291945054719111700076,8577361955269698698387240887156730466793856399467820601152272756580033791343759660808796872347554050951163832598371949,29858083932584272730123701480496750,2521466940747445184898128752362395045237568123543164,4199325962653197797241613721213,4437010450491282843585693621886,4199335635830786269336103493247,4437086614293658086721343987328,3169281252668782003083959246465,34400789154372463027592879684165250,38803245692984348947674147368148181741641347,38803245692984348953718776466135563560197764,24015393121575798863379501210181253,16633566715928266136720855397867142,4736716620163884628737413544757686574727,30506536734620435123429530490543752,244597423605440923148112684264132615817,244597423595527730689204753122020728458,170158060416100402489559379460521074315,32453885830527166577005508574846604,128285918017289500638190696432440450701,1176136169492773070303718566468123406114446,35536663515717579442617106156461711,9634972838023614073877304019213171301406219920,136262178447741791850429686239812066961,659898153056634926764237640688295488628917325199650208854515818130,136261529380916660499029132982746357395,32453885799094652310978001356725908,1001911597385962712688042907164116481482389,27720594975988344978019713341515456845696363917570279337163175709941538454,1263271719511023984504821680364992801775255,169188148324306405511746269648184750425277542533762679676568,169188148322114153055749915270879215922648200316503732625049,126764632968600559258,69017936546041208619382311558811,27423036036832064224478404014087837,26773998929514030035176186486005406,2814936043553380802557475767675821804854944,2836714115766487609950591877813553600765602,2858492186519260925880787717427088135921316,2967429076082324593615475382930757362556582,3010985219048204716938787332682023693622951,2945651004599344926335928168654102345719464,2814930727371564408624263551956179493166764,2891153977561854624440059464020895572532910,2923821084786264716932543426334345320832688,4199373110760162767775937896116,3169243775968373949579543355061,8073811773133933515080201604500791545171812023,244597423595527730689330853911587102392,122303661810090528225743513374509211322,80553385211664795711911521978771629424676099982355438952160956,163510703314321730372441085241742532286,1889953982472895532987431555301493928248338828021694203630741376622595936236969663,10705049224174427247736128703067082044017647296,122303256003417948548090835301592473282,1418091169582039409928548639903431852687848432649400615676255940,233962301564949377948124805230182112966,32453915541088109462127916481748679,8533844848983805534306934473,220661827315511249523337508222084193995,11355677373493124332100017926587062201871740279256940842817652891342,4823762178032818843456176369117701505505609568648306213036311985888743774608585042083974962672125361025372983383584132011326021329,583287600298285435186131952829658432398153393845789272841050328682684486769588389718229641926117516532880126870924282199908055,71879655311373836396359079942699071791631423646694032586680583010295333914085520952411985651918493819164785027113463946972,71879655311373689605723226830089818405431337744958651060158580519839633281743180136811865506178189920578947774636441575137,2996122430688147579315914230056349304659615638588466024531343231397468884194977601720785026247810818457444828806700441446,12848960475441717924639210811975569468245895325683843964775,69691375926674459633988532281214,575864912923264636495653336271952660720661076903527250556357865596498388255712234536261609726760943465961860229020967340449665,1586464052295684555233123515584416980375934866781478789,119096660202114753108156359811325971612951109630997062138844358427087905457843550682688260758207109704786925812788177978647707550010321248210,4823762260674915402217200750784012792716034278776532357990761457204254498424514684102507721652498264442826887085293630744908898260,588838146411233245199597351089878906422025096447475688781879830970372298534600969691852649261135663747335143334404693793284054,4762839094574153897839771250749965447949493086304538344541149507994397867033931758665202755523130545078726288415669857384459771863,38268557045504173240084190229907098089590515951980141004858108135683674992477302536263222999608451672647245862910086191624410424778714,313898260708782545712212296736509606110430076898,2532110859476095477939583113897902585789540295754566504510702360340014099971537847578772616370059421230720030528455679971,71193745187807706492771416668666089711737442768455489319944770793409707137396995742218199525109133480224998046073752756196,104664517453341606433042784339663149224098150566648382679523301,69691375927707477293315879182314,2532114555217857093492313184077033072587545359004647308207917141416411545746917695088771806186199406219871439814136012782,4736716620163874959101888202575783829488,71887843542439990342287799876014541659350797130761288564347289935241286075653410847087898062715353986301391726454643990513,39520561597382873884155648383717540151299057726409408216513587026088340269663086350413683831817588962701135843743261126947038812020725,588838136310773265250084674192095792377293518806701269484819101494767495859794365473899482442308443419491991556507899158175741,323717188875822820654973617008444332945680575960797771738322840136882129510569832866780456550841161500146831624488358674398777483341176831]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 547904181754606229084718949061230132952223347228037401002850538452493489294956425029153532684612324683284202795138316959746121833191910202032782749148835954657031714283070311234751803742462626216731699914182901940824145994591666814924755929046843302189827091585472056540539503579026368194426614219217415817088024614298372267469139535654023757193857259851983657586752248011647845509909978434506676003697906558413170693650598349607746121486602986572078875986493074486794432055698057637230307277853469473394038421214442807096059353050096644729089355475062939855720319164527170464720531053138995344570265401299782754696930925949452085998293308054950320453898796266319615243324941355418621963699804164898194445233596900351066211304756144320006533311035126151674608416145937738200433043555179408501676915389901114706569929046350627629058119744666668884005018418142365505719827434483146838993530772949938509758950504833508843432120213407538880402349074409977860171644379627449402032385816807831991924950036802458716045079030320711308047269239841501123534670436430206452788021870299017408345481181990824531122629337022046359427696427642382525985539449113721749261316444761948923963776529237432311600224463397999177331424316967965101430067559736774151413838892254918244105696094464062864976133238651929255681872392313945930731804600747743659070924494015434456093659214579334876895598812353876417641288264494555969198179004421648030376808336911738739027685685739706614078287294402902660105895918128660780696875793621553594756792114291094614453857266653251895857707831257823677352647747975947896235281844064383158161404840703950429027071027313818432428551977511062840178611452787904212420541923733191852491967869295545902249687536289420729322355126546151532724658615092209255165480899972697784333207675711311274770667547020127299965885448507082240086544363564328005651359355393519847246146425733550348250597687862554600874141197320642121075716064034871121141110288774323364934829006878888595678000511135078786817996605692310110145686415874957670249322359362693402256766224501742038708026144200270448180089942579191030034601988514737630139863420071864855938832634735732652069981969572394708614483876384943770677737369247714750256263614711695098618060190418964909418781922430291960473991979604187127969047181686991116064392535250906808718667696998144436912599296108028490433391210819739202729572463018245515748752785928727628480342607776303367644404014130020923772771341637436337286211529966771288451706358822676382898880885049692899433221661229453796779609105087568346798391608281629854702469625766040407684382609004319616392315028848728229144075546036288462140335148731806213360260569646660957238123833159140713448499391240909515362976834048707501711016490415227894545916962824643881937791430710858771995321542083237977767731264536700339913175025548492403547977616137142850352223877254400903129687979001520969202816496807792673887544011950330287408843719742848152820537504611819619204393245896236228090527283486417118308155778510479098884002747024509407793096897896336841116171954752043068972281071554704104796883896294645365881250348880361892092552780434223372460322505317929577054958991504038231951418399699304250064017282971943743041471375249449044669535209471564446028585064421683565944351381726217974716183686895474841000110344017)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [4823762012657861977256124316390237428218203781363497410232377438367325026235678827195383233144345346950167932023740276853637750785,4823762012748652819623368096095835470615467289408103241217336553141212409200600353427069676816151358120277779758765127922964602897,2967427747260402916223941404964564476469267,4823762508560814322348761096418959503829699963817759823469138584974165179629585727558916028854281810875140087223472062781777354776,9635038172238062894062288987299927787488157812,27098557110554701905088856520335589,323717843233317263331185252107224351520990401032919332670454327673508841650850292626465968871277248741517965003430000120326994111492104432,440670685697042706155643306192588365616097772155875936309145982791634215017461949126359881696140354932285150612841695672069048349924340599749114757207456026246786710788368343300,2967430405716394486055687212578685037158662,24309140885626566414948165253199162035877814535,265862232723677339672991519210048037254,281815159173340778526134768151724007815,32535322501045829548710212323910025,136260555765832144891215490702471569802,9144301998477233014609364077439847851946156436,319628721057752819506075496277171980145101955536320867897414554779249316787027609589864297793261504598352220055045321872375960030299660708,71879655311373689605723226830089818405431337744958651060158580519741541586102715820467533592183232732918224086395686855079,300704261044991004372639376809257153093836054953,2967432401262328468137103725624361966477738,21724293547512495129060254537029834339345033636755949077958040055787036043854815889708967966734016656832300377894398178956547195370621124950991290,801572218253758201750499845321028010537387399228942849293117630368787918546386135868219996043192814192811526796944232304715266737896369163003125400800093060269711817,1458060336552524480832452460045703694057090106942725007199601106239884451422552469919263644154331242830835808149139662671622432141496520937959071286403583]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 78995461486842487865793030534262016205800162582773292232116774907607875253704466228334045585361014225033086115915655444799169721245148187540326643361829572249089912820901565883711252378749702138221002151332761341200466117092296703855244368332874525296212319944268700694478244761379913334554099104529862066279814432925375066482429726742788244905619385571022037039794205842123560619589923928386338363812694593730992646428524999953891084754669393059915175325698612797087128650348481925787455986823040332051321191952850443808581389015905442243070941256969410888999346260591486438960006681343602383138533829647930935668268794333849735171001301012303448037599322593702887609640446276673196311859679739290761055331189179143871587828885575406408858760920284804633655285319425463966678562307369259189505537424113453175158293787048668445149853017921869982848519685281044284490820070320293438058177799299136907081776069283640765086896412793851232719810243822320888845585949702311280041205759141954466297223516668765974679327550909202236469985666976843846983272948620886634277549354388886100856638049454298209681877051650356334381713914255847814095292171371593107164954830368526853185919189549317891944870249906313972405115160541509770364083763106636544500243956028053584837146224152972707913429670470503778299786542032528044063515017160842249532364378317735491391209761709018867781815472523837371683501709582370339113798624815207083810568212796869726412415981868250082138093480310353486665591575216649327599528166351337218317214614029995105678554651429578727468175090082692342341365364173607205488036574288142473060868504783224244496150717812366060302750226691747194942119369929274630117427202668085928047207487778279797143635907765156204962747264936387719127873240364782111209173985208261201493450220374664131200489708145564345348844677480534194005573309931823359861638278674894545991559967650165946569924251376590822494718831173612492439783823615958648147706455949130507809505314649664703032292293411201415946510797732157633072418634922886562128930476403651856902939523831418415810948055337452890934747657752411386743294329444789219153597193966574720801372629421388072356290154563752216691909670938095396192555099600790218860618383696328600219182354737034130302720320004248847132682016572149956681740116371526236808568819179724754401769458421407941808835851405802561490028467775575350342238774081906839331177318173269867920089260323997031143643230364281122973245055033890333886280831870121499669692931725424086232095316861482207696663847214268693797097978480227324931053284147957956224582033776465019755184919647003007713218834181742116367747419991361383333494977467611808819611351141410199796502111788225652094142709971494386676303412850425573401640275679370399695266330173163492003313316114188939312230007686238901837744891079889192721749615954720595671920)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2480176842902479855521278919797947007565889196368390,8207183557138646914501288455,2472506591164683164654126553410762443638145026204168,575782280927166005782596172879657473593126268402184696563433611386367784183921405231069068419278182462700661230345965336109577,3021868273832037004734225569171607451181578,3010979238090566973903397581733790868414987,2967423095124686850580085631982524537348620,2945645023641746788918429657106891371815437,8262797686615782008771682830,70285922964741925710544964216119209514243472450946864673333407948126610639196704832311563941724071828660292695723419476495,20743052160828174155281064869051617982787914102821408804951673735905420035885919580467239392158531203844299528266659928318480,588838136310773265250084675832800891382541943644448600565572351911448418201817820809750761094972089078091341613574911162425873,13560244974684843428183712231067899646734812616684136931858,15239602722981152996684781256358168654894036827261415761588607724347120700200782504467,24309168112203766376270893918418161478978871828,37212286064125713933346910029256391810720277,80553703991697422128367353965500521416641949215252187879416342,2532114555217857093492313184077033072587545359004647308207917141195720214144690456730286721037641647451063720078355833367,39516258408436963890966304012560642221665366644512188557179537030730304155494673303054717113383825710735683401023696719514603742143212,2651891302186583878059113102664774699627079301361810190180424811497440923322121080286739253751711017679724167223328335353979075671467617264461,4823762012657854588928693650981648731154788506064496799619638052485192274641573721688723815053115759054685118790984947887666996058,135573316449,766338759793895206486339500570418319042212948079289187,588838136310773265250084674192095792377293518806701269484819091617722708643421529093323812027068996328153343502993674878428043,40891863462119040783928672781083533,196734181878692968323995854476166865852,2652190260039376808234397300946368077925685614694909978049821509884762741730116357774696940484041902225583247389766162820537762572000756343745,16257935248125155805602960425208702913896293782282324541987982979305176331797259437256206503023296953453195498944772944029138124247126837233922339088738174664657246084696870942262679256675272205309,16256121015047188566128358292981759404057219900540852383829550005969354804956544737391251194237086447522382554271678623633870965753739507867033944139981061557229105368594102661857352194493704676351]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 2678873253685185896080015890098706385949702005665932431879210689328686672475770783657862815008630126265769140570390871949066416696920701201840047660862216684328805334564598286287299763951580065670589609471383794549105645918769592575906010881818211812341512957917959912217232179246551619443370789031214845121690224078566125658976049786970313826991043345747104589289812382038729636848657469404926801847943345104894933246190436287050580324499668430921874729697291469454256586783000669603378745520700948147647508468194764687024571254196178734218018642097163551745644843590863205649602830294964608197618347191856434415432947546581442433622151689248942035835864408387476268020490061447248770754784898712872933753460030005802540275533326118210837533554893834064304794295093204065086658572840091960223949143015695901722703840823082307536168603989779411979219470054714899920592586773518583705608852550915864988037124519063478957135608788952045281081067943848885705481342379912205776255966300664079308297016636983521606038679596780968153208390883874911472593839093511886191751889588057663301497401527091419372313216779082701993472441269290850464261567026794728285376202552553587400297832371409663181015390256588391168784746971958030309099361665164929562759781575228014921510884546062527474383227146954041664851002653615621891991072458321946470243189133300890472597806750098433410095219368868568415656418514824274786806613390692299861441574423046233423578403658258477268816463578874898445227101584581660108834306340510712831946564727840218436900706900180587505788260323091838526658604706484581168042751458247390514627675948745067901799483405331391819403616177232201762516194237679045168599508103405834941254846134370226951564674901916721397917928364428988981021291259698787706892624959447737670057209112352706275524703472054046944247781314228826618110699114268701205931361082737260519156433696220029603895880522174836998054208054699005193620854820059952007515514385203442936785209196447290963889802489479431499121259978346094439844368707843125323214395075036996189130403502699727013840638944399420649273472027427101562044608595869169917811854729003640969151450356054371730452455305576770742648178308025504522162793701107513747346919015125451824924642672335536145873721644052168436187864391226223022917669138097303601320818758271509318536380034965816152537147472875990919043491250054791808165722388308548591977897057510930133502802353589925677225283672120391010622158707165220906562068031986058221264867349868436302309888227355119074111258068593264661199907543227873375243774527802425881639005188869215312653225707647666643232725820466120799679956231541808274751298117309736476415160942276731012996562581767383942384146370082404411166964922854699501272778928983268192652112157654777084708645791174561291319300613243559586000582500525743581476801658943318593688398409404545461)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [5437333711378062570549549999373,39516258408436963898354631443217084175281867292619624629869828161632277066673577932988490368844728218416278466406789787403292174820626,2836760639152245844195496123545462643270931,346284257679301406187936085876218963267,71879655311373689605723226830089818405431337744958651060158580519741541582448604887990522769041324254946474147749461861701,169927083291413792299436434437464243926243424219953154399501057710365217223511030926791928447165342248155168854856856700427806023,2510022013817178329815184873906242429388995704091346954655377531641261623635414485056171958300347288040392866384868423145089934043495979394381,4671454717539379542424846809125085690567546140651831013265300401238567766105101351926194860582391409980634744392573065777752679767,570245937188547673766373882174883016134563379182358841351924677725944635682317297709783108781845566952102084829636394710312289,2003742097826665192208820650085011256943971,32453915545923369748512685433431397,21038362097420821400801591608884763966487002238791913243372393438714299437051302258028444851750587712533276066951289761057563196673405365971428714,69610099754461385957809311788926149430488693747846538250967367886467851035072275953513462960487870757215349087833344288107,69610099754912526309569022815546044343878195457448985770596725456631529710135041230931572276174475686686323250881385047404,249905005610832218566351839765571741038,570245937198399978996176072281871795280697616844465800693738600982592829080611446470719240453818538132960860412009263717786996,300704239264925598309261926737605156852411245941,762068185670483504466610386711744789556507252553877690095168840726148392314,27720473620024831960377197373877655054143556755790052324056094124268758404,8609089559560083567855416057241946095277057416,78929697505428317666586648259068369521821405160843,32453598597003619371112797466502540,297767842154857184562459473043316909454,40891873363220765341764092290704784,588838166586293384059716888523439061610844028170963422606294123193878722919285093289911245201866481359259187985891195502044561,36467498348897623836894527555177431273940371,32453885830529675334199533073835415,16414655265396122443637822035443348663552091544,38803245693227757678422257218138090881066393,69691372300930018442830211556762,587020232406452537194580923223203360416343385674684436633086564162680876033232846871033416668726313485968487417144231434757531,169927744478516155963985275462700098473679602344200904250253288531749849569133276155548827155876622106457445824845471448591082908,2874856313349172352763096763861702377547165,23417018484317302098922030930371318319526552990,71879655311373689605723227030371202561345452105035229561227093739190447811354730133660864536977898108211942961501186401695,588838166585060417753570707776747437695555364648302195260188524959697654252878142913981737043697340923096676053175375725962656,8589247504806682855256204705,2853078241866232291101440788986069212013986,2891189866961377399009338745018427251697059,587020242497060061552479583992788786062496983569323915428847046782765080842103992137505143147798510738058441378667332244710820,170604913767256983079038663828561631668754634471649872410909663316813878931747786733236992918437871333906166914722612918800721317,69691377136633296910143003403686,1408686809527060494332706942188392887514017638115306132626427884993307305921338579878650264437254871937350712984564225434709850695079,38313243082525767351176026633343068502336936,169927744478516155963985275462700098473679602344200904250253328970022336648365677908386458154522080531062064923392812288315598249,4823762012657854588928693650981648731154788506064496799619638079445137334854169254807790893291176923426495490438523065077548033450,171958839053606104205189629419984751340012059194993465583375797926702000993238967982920171736455296899733090497178187126550930859,172547492304041200809136365897310727324770842991814096889260,38313239094111395236626066630860337257162157,23060206526582506900396989379628416297422628270,94535371519145407033946400935176720666745507769881295572792911734394642319547062302165739495472694939403794152881332400939727303080113448367,119096796550935879288357888583305619064060351222049067762482077680839895491024324514832364622126626202193673736810285066787387842405981070768,4565710882679937474765550681680714126351752480675578861584114391957428793926880020019946493263260653883637416292588086509516727729,1425322150026785377386582426737950367264341876833825888138290039597542100388822836561367214497329958573011952407630147223728630638002,588838156498146831476584029433313172058790230547888942021034177964934542765973369410695820521645179672558272006678610207417780,20991069220409698699902101489728583209425473781158121416366515828853764429931406989520043264439971143777209648438422582437301,6447292413180848449670645117130952435928622474802774690432003543607465557992897,554506728604706362029141212902041026,570911791224741243513593725497484740,319674165115393963422379133743973914466767192898335186922308952148231894254534747823684453036409414844808975710283986617472788695359792585,359572238261548639196685206006008063435,4762839094574145278049285136193348552124202730482508642450364765564832509461335815720761507313038647296253030242034849175119701454,171958839053596251749598015403856553651613481215247330642874497674910770682842101648572112631212770643941882698331714621697795535,20743052169447363010742357196737658004694329622682601770365995135251557518195403342530083132671698953944653989395635946759633,1785870989814090243561679597899646721172946,136261529380916660499029132982746326483,2543514742232719895331697714975826045880374496406109159577547863843143176588722797512647011074116497914544829904757817533132878455195725571547,169927744508792904239102362193178390506646586754036270570709179480408366311670824847247837350647727309934751894165623587500828127,11403630167338550424241280964887036550419737648920305913841515485742099186441156764201062175114140411260945401447564611538508254680294889,11403630167338550424241280964887036550419737648920305913841515486625509232274595512476570502732869426751793495487852186570016547500303863,93418538330837405075384573664354603421038490819955146046189694850152467343054946054253980383598010306100055539269837612259080598238819100159]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1427011985793637080041870161222533138490405315231925994537767826834427952263330126360808975026868882497675831927660754413702639387343034684251263145965757117814063384716602238811060375850732053503260235374191940147422701880241766988869041054696376166199367906543172256959707667922910714681256290318159112653894852591733061171662237582768926975060413429727200412169882533880521847426025098685020349703480288154330090613521635051296291805212877767347296427157177438251867049304827326184512876439755231644858565875973798782594159145982817910705601691180125885364830673712402207756877822489822623457679717733180233017401516058770287755096699111624130846805747762838020770130505744189416786953972128020138787820324728442983613195724079382513673604657831639501900744234178461199121808945010370105151064010442233149191735784012468683443522556534785238750317864130974566873601947843651497345572468830707302222829076930456358311965173462800542835134984253346275854990253373179379897776384995440633272340040673334651010098089010987043105266669763573740705330042328360466622651968743255874632781512300585170268874140275696480867432679295103259924199585330165574750156456948683974824030835027283540878747279335547102741973947678604706170151871771074875858447359457909152727179103574886734290597335836867865139145632485325580197730623022172268713564689247028042298121745519503419397447530678986356342257093462118638557500014316740706014846934093739946065247506508533840170439231976211024574994551317914808879525076975449667737077542141555608573505199957618150092482338669330483026149061402292917848923368682877616708901098583192191807005749699964215879470704811739382683659160584901548317094544740180838329184144035378472612587249975904242138292841789367438421333802684206876957006514678375420382170389523633187401999123900129553689601588408091982069196026099344178092849846395263011953927334292105333285747336249368578133413055687986416515266198831904149001508345985457669983104419866394620598186229504088689626542879998283796953125322768686392706610644104978265086618075297344214729499330506358930547768541274229757617689272233432706550544231369243581524674353026694209718805803583185966508379135929624876225171179787313119936446310266657087474562106241858259648038411703880237987319315346388844710018150436527313151610690059015052360084721289020938327972938791376990569727887510094210118629461109969001243903988612564694350637890969836096475820069514991381739745366293001696282717615655319229177597507645724882155279578957337940020908647029579962657219062862170284704003351245251449546244002185088950166642454969191792255735486189311588472509292410515374934535810346780095915420810779535391121192384907513479931768212687762339381304976165638130983315367495218467042019142864283619399243777782825591898686494591457827921262562474260883078251708899334591356468501431537570534094724105156039642190938412025544455552594367901406427535518880862905911182431813719620308440618022452139265165276446672458994592826563987768192)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [169927331318535662058610930515632577991779709591274051574491276064526897328001674094776910132850804903653054909515870218286638898,2532114555217857093492313184077033072587545359004647308207917141195720205741056042077594941366453859332436357056743712572,1366735505174316257343982635888439569721166,1392044698161444143584140742784062078908659380971717030498231870696805935783854344106123411099103133884938986286659327977766741190496,1366739494156714568176658648954740709042070,4533362769822450288678630150554562836516038838423977466026106553311770451003491656623250232883949575104059273550981491261561743309,11403630167338550424241280964905415896594301115015329119398487369129998345240842718198451860530682513982232545561629532261424689548732371,758607605081203980488042376466499862714145481253118515189917482502967765061152375213260750141050523392192361093558573199109718511624418470288988893149506878067288028,2492242539173299163706940870492713224225955640476777470428599897190199819343677094220180795697774525637769292900730683171512569286828568455165,304843548341602506518896397636428378610120009727]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 7613543921798666951810295538821515400465710333163779915990810575623129881319683084297289046131157423432470994841598356303571844661595899539051990414173831566545214405574204044527379722049455750643079328064478141812259663498096398828908522394132249656738688924263551203594835549933070207035270229625910099616885529771612605575035227338959087234009290121993530600629886860486637423405592234996450935295810381467347827951573803836819279072653902874319659788645912211261756388344626393183226800525300814900879924535594605762551893085905427439836955067165208365159578750101474833594074282466182139180242766475970796083397984391776524653779517643877310098842154637492869730723418611547746946026540223532610459699069975798599110873417250407607633694230549638572924472087542596288229938772263561749111769536735158836169139392081070001307856699888459318298392453517486132828385754000493208948726454383680122490008945098777808407355445699344557356910896395814080359506194646848139660317248268468100091549895912098790902910674687768752255880997319801707027144653125708157688502751763666417887550191819193581342000637815063983065543981796095220243709076625846055865066522267158770350903148647467248589071586914243446869575929991007908587031650906622034925962033413147432940194440206224665260960948926748110069332273681393437731767741343381598140296313707472462962764279345580049647615628747762039374577699563528819685621440298427720464023216289303997659209569975065088230830613710808254812727396536711892791182751936598676439346952572852322654509053714935763024320968436916043115100441047002106601624815865717668256334118896660453538630062758654973283943864564825784444389877854793573718353669847743019689797586160494035739256419331179970537098110907333447671970025407147372035448215211519884510722587406474874830711018126187724761661788383049755825274527294757496710666236970503630232876502571799330429280423992085973719944909468566494242504554505417485277937577998996327194912608136768453501867756261585292921521714921878306533971055565444134712423459567310009267268318728007338228390273266162619999397630993754927419989509376546333025384041271479832619539368505071908027215082889548390422183082344495864665701837796869640661633707461848780566143372457935863219323232694082856767141403277953357928778102665236374044117252983529893866740902487752855961096575381178117570719009974292633736061830848696904916780121994814655665289736127391849400295181782056309198648418919129959228391477772209944649261159137140530824915041343420635164731910675112010708729656993338586199779125760924225068927790828132399467110043570692611623421380883525487924921237414761497263167663186011339617118113754249517510902581067689802024874120218405791436028559914703354543973730822531598554955709584726429588427595319374118980)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [29858083936209869435160109865543983,309096015041242320982948386728153451243596845581621985865224260399868188865121012890311384510160361449072037906721110,303081509101033622453000683732127033687,32453885830527166577025303810976088,36348603708474949747414136503314777,69610099754461385957809311788926149430488693747846538250967367886467851035072275953513462960487870757215349087833344289114,74910924863692836582109810737253457095652670679390,281815159173340778526170805745641302367,265862476152238097264488883459977357664,323717188881238686882754747905496609926959717399416684791676315535237744401339487216288666266260700774637358923463884784730140956132747628,2651891211270735807612449665637676849059828710613264994811568102021108918069002833828333558006485237927072700280087190629786204388895257373056,323717843233317263331185252107426197320983253645212416113974272394703312503920011603435885399320513222798299327768935814608980173918415273,6566535397161398902840996131321541506890768799947585800629903324512309214722373715268442318790185164102389814834347032607385089239616019693166384300854700925476434717183]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 32384723876064564142611357891577007904606189373934135802920694531447901763636837877866346743854444835114099962989327681030283976741281344615888378713263759731274137519846009002435798575579276725457449343740569204913115830452501062943552326104035233887775865141340021380055290958420395113368425378146634344849095438637107701539488208648172054956290133357363523913800327977970420218595505856348663117138405554378162169572764889479393859999694068981129664854129021205366386008268224594533217228097123966428029919411569591951856484735988407276598166695574829602913530142764057141600602736540916021264592036185470433087671881653933831735507392851266375491176574845233708006203532517475788704476268490361952373285421816142789411610230495853961423554667205757185616177418480626797769776458095681196262161465654978903138091924769229200230363859027992343794286120391292268560229034436019378274832503445075857894552230792013786533627852432542674020265236141048334941750833376242523770011675465011383370351575237096548723852563023733495291171645891732087856345532397244054018607271919026487528953981558878831962210731591607315871395127633300159045967740152840132413490723136020720038048221475262386174605935051632866074478908469804690200789078736356591455149407159183438273669653900155849889980661208734105873629041746431488143574250844489918471741036189349501889831294896854346715607916154630138970032188067108158472923185541062749164995035301516313411206922779367753194231457358565934161556434820160548062484813599121713658487410888008665797210520847340969223763809093791370837470037863437124741332164538480076085800531703714801653637925598511487829462942116213874121157803589439843175152725220794303784460023024757191588899280735358892121539992378790265279892792820884036302508474095006985237451429438180887567660751943122891726548843298588142123968423964865983320842207752956834960522897720634750805645501495199764139040234738785226051541909033043478932528230759208606208712405647951755551919122585268847378188598660720373402778833576700173020447555920574147916113101327390957643611664216818752719941296445414914357022433827583701996062665402711514653668799515132523667115557157928047203312789275048646431707676065153764880935006292993189697290971429154515067272373467733461344755695192155455074793936207203694543323840837935874042057838637108291733533263645541384035224060254756655088975473657719843578503916557553678840960346815668374305926527401530781971396364535233787068006520142392115783845369641709477184874970870224554059507179651985835093329799648776887421129828891289983767266892486209417297183311395080811784522813786049731801553962239958441824623255945675655734128041022724554136333583533486503469837778535948041145153289152735324881084373321251586547312951753071873194381722228517631968384)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [177965421887714848778455049329427501425982815255609417188688397119103871474430980425920818453160663598104458320600387769438169816474580411616648604382,2439314162932590055935668003192843354876640,588838136310773265250084674192095792377293518806701269484819101494767495859805692156190287336985768260016979295206955647347483,71879655311373689605723226830089818405431337744958651060158580519741541585006589592469356403530469108381011821653737450273,588838136310773265250084674192095792377293518806701269484819101494767937230494813696014916698313275541090010130605371883105062,588838136310773265250084674192095833119505075928883862366519626607220448823666891011888464849029785462408096151891997404277705,4823785645519710897281439162111136668877523477014551445019596590916035484629189974728716478805267611437841389408281058878374915027,588838136310773265250084674192095792377293518806701269484819096558254265266876687231107369026261760592882413229865781837278183,4823785562887714798500364293121723164781143498463966074484444180334939691037244143852244934745436538968167792513739826882968398832,2651904203573940125081420353162364711707564078495962390075994807953001054402648551495106418133256630156338283740861998645645520874154806586367]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 477028565989470551602504980892840736712513139807965086745398723198604672555362010124963940716212639912390207265193796941377726260277601771892393370984836526118662930209800403504512932648905106533348622365623435680568692094058918919797762066632582168790494957756120658436769231423624549549062270791280170251827198088539993178865808708664628877557093746887585611094912225035959766375605130359335207653531943846279617295026319910723933674053046345261059387043675155501336286689401006153316333853474121150516652928688431964029661816069517485772505749087254329217348245586371490689400572043721726791398007443373458322130338624169255036100378757619880858399515757627729842512496884602918843449658392548209945823093063189362775913886641158930767515854826537577174635521515674368826391251917050541455749358877552164675173826441146153488431080487026058375866992095168493801231548945083552718411149085815176243171939460545543456765378266009649243938284700475728683753313712576757059558999540379667697679675832226220479114941716750724300351416003332506192478597064658761244707013385163555155842869849311670647902009222014411535788529227984665861470822949989848622770793654296260932431603126714132100923615153802923489725056515635606543403831394629229785431211347372659999909028053005373505992293073075723725538980122832070788811514747082863769495254748427406275014309855058131008886127361015970423694991932463317106146497898205384650023162379873638266467272469164688217802069067644256895749503766302744064778121787505611723316076228859568655228496208730553588777498551166487930650735959874258212354095332141114946642500531981028733605804924844849919991085143781617994003129767672499227018304589617390326016676149343312539282902772655532705126072487342094575413342214363596105273115469211952184161741590876400361480457359428234496808656473728422248683192951521811769549058306920312512946885629175549570014763510525153231979593590474609544281772057099378366606877654465352628215093281394172039202079016712618474229246263977830773096271744738192907392148659337747009232975272080910591781115074905627592767647514297172664180969692308193001348024861290309637695731494321848455412263711159407293146244289064669050755607538164020542986980243753388647192250392984090743835923993595878448923854951409504543088746635208172731148186482751965818091569610218742779208430379450336172891163155419368394495938176765531482307826520326078844852603556766888353154059500752645743643894345441103433194204612618729769686588044893207039215836034999152018461227495509896884224740105781293952782290448431690989195383388490044187435249226230987461146469027684793721959424715175522135938517765494686217202383235256279247343038648853310015776235788393249300541026510434433329860849134470024443107024)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [32453885830527166613062892896103430,8774371986251671094448636087657448535819255095820147834492014223601262400201245713865868203621978629155196972549909696,365737601402361765053212186286175452228956987132381106510173734301448838402669111823742445665444600684307517993495745,382975979113284349708584266329988283268679373063209739427401112665806341677699141466236187151956751277160417739254978,395289106049657624462421466361283162582766791585230191511134954354633129731292019782303145356608287414912488986225859,405139607598756244265491226386319066034036726402846553178122027705694560174166322435156711920329516325114145983802564,410064858373305554167026106398837017759671693811654734011615564381225275395603473761583495202190130780214974482590917,419915359922404173970095866423872921210941628629271095678602637732286705838477776414437061765911359690416631480167623,434691112246052103674700506461426776387846530855695638179083247758878851502789230393717411611493203055719116976532680,454392115344249343280840026511498583290386400490928361513057394461001712388537835699424544738935660876122430971686089,464242616893347963083909786536534486741656335308544723180044467812063142831412138352278111302656889786324087969262794,300704163041675408019046110941440890557199133899,2463369306447885243377084140634662817527773393956045,575864912923265688697816947445121079533653986092973743977942973280607657195896363265319532211640786190453273854230701501689040,20743052159596410192802299125667021963652761745599750292907850541607324023196770103419064273386058481715136871842644291071188,4722653366777495269352516043917138963669,169927083291413792299436434437464243926243424219953154399501192516687200119711441961275859792034704543189481972997630835260763350,4676909069105394925903251599885962685655,313862054662939795986257278021062068255519321304,313496019315415270241841741872965867430491183167580080731401083153598798900534880777887072730389769712019478302891916040156012878994975978,739649412784162657035976767724598442652634620354735651144480374929232080213,21038363958218827072755430060433590615816635489975898880573760391367307037610857543007526198202520230208780543682578791815548208384025648194235795,69610099754461514393731807232930799636458830664715222858606761310210780340047281621194523915637122678254323254871791349140,15456547098337431222335362347044974279643895072793165147368987533478850618460829049750672883695983328865690,2568452260871360288418430399492441519171358173175843290738494160127962616829556023540783839813367129263088155928098360970003851412835875794379,1365033770605917705623371210790272931129223180317732301,169927083291413792299436434437464243926243424219953154399722183229137719954395493453275297110886825028394755321183660104896064975,1392042666323261786516983270911707086243786131209856240845238002104620483568746479556431526498663722127698083904111290272629135617490,11403613522520160555147126955308704450509095986871142324967119054808904562681464629074383333018666739002704262407130022535848643096849876,575864912933117092087267352400150349119239056649662191057658115742425278306120092910233348742556118054165385714221962263375328,36707063115356642654196238533494028869152225,575864943197551788999139369856604306038922922745128176331727292351834569114053219002395091935113214027600555496430240692022757,128285918017289500638190696432440421867,749587630924634415653573002559517462978632794845249195218571745794382212588,1392042666323261786516983270911707086243786131209856240840712664763362870337318238726451797158187373546045376578449692252036931890669,6099006661050230555025271037196006318323231691761519564811211302590881829334512,4594962609187924065848248339888357560958282278417256574383116458274680234573945719782224148638243615071099381989002572371668872698,130766625560838713681348431355774432390356782000951092833235004457156644369200999652839074422099808991301447167]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1476143347316232319983368770292784168562790748472781718244621783539537869987887416270527860650866487621429096106968982929821496076069208046635044659903394322260282287663224460514359627597012486312501228148851255979284661724705682385989137586139162998966079185589339521544561205849222829153421882612057060589911934598406633814699772372581001534808888356265498865410080068447374962574589664399200315018758302366067377626987956759106545496846118251778512982084641657824167168434535368431446834380415590888393346377622576709923262794253368962752934053523642105143543119964244091015605281083487111363576614469812735427194644922512202721363280442948736069344319852016944617438119000407717393637054355473781773883402094146429499163302600843767487617994830068512995462200212748216102708000971368004886670246779062190059818648151933948446315903073806764572442577796399266895080472471044111032776092622665880655256056837000857566139242209206821946261684878022162501850252176112570268158152363172244721033306813361698479789951603690249062288599444449976828071381039002440074769813551989364795604314027824131439624895769768488935699650886347509869153805981071552882766056548187649780745891521419135966101192783241525645082505110168462534630942821820332617770391863268568284941812760046820720384297548873754017974605427695587415286429099316435663027113061483161417648045751094291394653229961379342460009002280413518414684773261270225462040478138589920415446500510484205398527264816418280359243256469569012685570707676649809572289940253329001081374297262011270352910336515064807964475136170693192728301476312308823731806049381089424659711230275627302031920571722489245209962783882274553492641250317415038529790413281450213715008371228245910537345125735548015114545212177978257360103036961596533852933743183594161424999140483353934377953294797125426423282383708502710619680198265675743455197584456299935814724971404343095446048525334137107065680635522695764640364715192283872369454665408756363095399268398113304889634270921708656044528897179470936476442691801329218680467721114467509598757088661636918733344902941076723005554944125543640008265796859910672715402588572217171938795306005148243165406673511855021483583573331221081026016352070056772806934735723439099273981606717506988908475417379055477606553842193883133395452059247993803612300131041528835833106682136055788391824794464422142429303743033684758227049261328808222886649187683322034306022942850683868597697122981379484788300789134738127438194689392671495660719805680849904807238231976567033631629831088080957293768994542531179051268599221431085299658334093468206456793145139419609976003514667225306704897459439563496521525668587739491860219671894575931492299265536552878840782215953509996037534694033264266275812461750186807731115770668408536094268546862743999190497547934033419783308074278695722541711540793455714998018632843252303706303044610377785038829888391982698054856641)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [70296009878328202697223307650384846279377572864200103827680402711458788875572435356586571079033880125833146912224718204447,4717485366667383902172392130739836196623655541993695236557683621488189177186178560782052429841184261330684595222277904657327173197,271177846434513826333103328219351494227,271182389694265044307278292403639561812,581401256661882968511875626976727118179223966123353105767866792671287476181566881471343933086972099960967395756052922723577429,34400779250852148744550680491175515,20743052159596410192829178250324571620445514612559016383106530773401182308502370887132029872292848674544184803275653945339677,20743052159596410192802299125667021963652761745599750292988756709681693174668185117598405621338242838327702248975960302006063,316585083893671599526676368056489886701494158950501182487597421023576312492273922597574894565848215850109714922364055345710097508295880513,3077833288301215015007326824284319268613293685658458997148856320024611223827436913937654379003494047174831722945689034606842151546728,20251759279686969019485370963902859207525525006235840361,362234832399535420818180432880251023210,1392042666323261786516983270911707086243786131209856240840712664763354647234101670943396576508904065179114402951267390332640082112365,11403613522520160555147126955308704450509095986871142324996779018646304434411842774899253886001509033885444521907526542466025589301161840,24487481494388655293244004583886512835168153459,581401256661882968511875626976727118179223966123353105767866792670885668110727133958912374218196180766711884103756501890477940,310533943016597626775361053185005503589348657194636926183549913310373227568870774056622269599760197393633991478579730720606758588156850041,11403613522520160555147126955308704450509095986871142324996779018646304434411842774857349345680548052024364921570219160203792247305645949,69610099754461385957809311788926149430488693747846538250967367886467851035072275953513462960487870757215349087833344290686,169927083291413792299436434437464243926243424219953154399501192516687199849947325784603481935639031901615515684708778662286176129,11403613522520160555147126955308704450509095986871142325004189712357519637447837663256545688652231837313015342237176862783710902570037122,1392042666323261786516983270911707086243786131209856240845238001996767533064650691965283762099512369450642112693199649031074338680707,11403613522520160555147126955308704450509095986871142324967119054808904562681464530985688520791200071087591983332717069922268945835995012,11403613522520160555147126955308704450509095986871142325004189711253091924152119055883438736447581528788735652690507747120760970113298309,11403613522520160555147126955308704450509095986871142325004189712357492670918951317939809912104118312904045518006051827842532029598117766,11403613522520160555147126955308704450509095986871142324967134435102404702847768815018293400711067675474844770038692876372893231174758279,1392042666323261786516983270911707086243786131209856240840712664763354647234101712848302629696585681734973048995798627510058307661704,11403613522520160555147126955308704450509095986871142324967129910317270567658410952369677223560027265855368836363124237970923517823266697,11403613522520160555147126955308704450509095986871142325004189711253091924152119055907389094886180851444608851667347775913614388402171786,11403613522520160555147126955308704450509095986871142324967129910317270567658410952327773048614475617384632784839482971231348619951058827,11403613522520160555147126955308704450509095986871142325004189713241051022787734889177021444323808971084938073623099353443751700021227404,1392042666323261786516983270911707086243786131209856240845238002104620483769711820795212065475713156785637921935719573633707433635725,11403613522520160555147126955308704450509095986871142324967131719568664857935622744555219457282768174991288293486670627428824023927205774,11403613522520160555147126955308704450509095986871142324967131719568664857935622744555219457282768174991937360308175496338266000424284047,93418401976485155267765264017888906858570514324448397926130668939769390984352480009875304019870506251420869659039222232321750290637065924496,1392042666323261786516983270911707086243786131209856240845238001861949691544879381451647937319254892725202309951751068257031572008849,11403613522520160555147126955308704450509095986871142325004189713241024043094812085314582573361971499629013381829310974427976719044554642,1392042666323261786516983270911707086243786131209856240845238001861949691544879369478295639654136959907421414868526607485246233489299,11403613522520160555147126955308704450509095986871142324981957630119527206402065264947127763439654901124121179254879449820986933294247828,169927083291413792299436434437464243926243424219953154399501192516687200463002418294632683299843997700153204328629889508055297941,1392042666323261786516983270911707086243786131209856240840712775245227603329583102222627600726580194088655416531694341565720419217302,169927083291413792299436434437464243926243424219953154399501300356473868452506503356314583672304790715498317733219815415559073687,11403613522520160555147126955308704450509095986871142324981957631223954919697984764074743655810193864408290211761007669355370642675969944,1392042666323261786516983270911707086243786131209856240840714652520233936590014392349265570924686132864495619075889902288030547423129,8151566181466953185988816794,581483888667834205178358632518428902957780496454858581421577630502257727531628739349747457031293697975369911016434660808961947,11403613522520160555147126955308704450509095986871142324967122673311693192607453543551968881926599765840118872186290689569794541626699676,1392042666323261786516983270911707086243786131209856240840712664763362875359563639274554818608401252290095953168076682238536502587293,11403613522520160555147126955308704450509095986871142324967127196440179066412969020857917644227350291851256041063928544026632421390790558,1392042666323261786516983270911707086243786131209856240845238002104612257050394236886457812556311696625941346541372303628173085618079,71666098902068231311900896508090958436759259628081926646861743927035542214953867420069511425799425402303842225782194810784,547204605563700181110692641332113314,564709593449929191388339770643887176201199549821568455127817389582832662291964986933502778960396865403491195307380889996079011,568345401278275558682577545949841297713848785752966462226674432948070023101559564343204908770284409657957354290237009612091300,93418401976485155267765264017888906858570514324448397926373613725273102205365978077961462503776419545442418705315428805313342562033320701861,24665990914441919475595630612341086096374738854,20743052159596410192802299125667021963652761745599750292907873578671126520081360272982175559314829150682829529937701129793447,11403613522520160555147126955308704450509095986871142325004193331964695562142911607690766134694797829452119671634761571530794832912035752,375712071235042300257663230025335321976989654625019728755713538751685769827161614774430376982163333503964312076286544352100069290,374358228610959871127009707474484206887421081834308880818618578018963786766709649138180389479182796600596445274059296514292953004,368942858114630154604395617271079746529146790671465489070238735088075854524901786593180439467260648987124978065150305163064487854,366235172866465296343088572169377516350009645090043793196048813622631888403997855320680464461299575180389244460695809487450255280,8153984328254087623691055025,1392042666323261786516983270911707086243786131209856240845238443843321941459341421523316694389204615023739764127290527831566179217330,568345401278275558682590984418294364539112130406649872892343162821053430998771156530266687875888796150878713979726123153600435,581483898758441729536257293288014328603934094349498060217338113122341932340499884616219183510365895227459864977957761618915253,1392042666323261786516983270911707086243786131209856240840712664763362875359563639274554506370740565541028455537572419293435773693878,366235420883517489540606194753641552348668864993989010145458398719214415921489057804070036170057080925130150624193714551945015223,1392042666323261786516983270911707086243786131209856240840712664763362872546882557536768499457957442186027173766361346195325045551032,169927083291413792299436434437464243926243424219953154399722183229137719954422435870628684463855241653647743256125559030354653113,4534716612416255969534166595336102346227284890403672340126506034187380394625403676508962531697554063801279659174769725906865991611,10875190042583587910064980747314659431203915975108828973197469527996,4763516511789146226034679342906084882343898474631127090268412832368036933439473256745791584971647918675270014524359533999360683965,20051239430799790080655603941615183222982861883746135998,11403613522520160555147126955308704450509095986871142324996779018646304432765534699516061041000325402150204568921177763083998889519460287,319674154024714525731827497076928236817061666837820488019059948548897013704905065959243076389388203192790996613345274181774473313950740416,169927083291413792299436434437464243926243424219953154399501057710366623318819686562512658730456152917504262359582259614125764545,25122755451133814870654351868809427439685123435650980407366900179725859459237283705631825149591048823926767450518080029737121921542238147,227087114043296522059937491693694622463608400333213010291340788920143229071300,300704195708782632429138603425511290398004326341,7454838322521278418164168850984653613451651968527177467509707699761095,1392042666323261786516983270911707086243786131209856240840712664763362874153820601795758774999919534527189776287383748357400469549000,1392042666323261786516983270911707086243786131209856240840713106529052249276693944934527404974644408089991681613993129043968770813897,169927083291413792299436434437464243926243424219953154399501057710371444132973416351652114755650902949913275616758402381607186378,1392042666323261786516983270911707086243786131209856240845238001996756013527824621718893869628928758698885472063717980458868059254731,3022379894418798717815758540601457593877036400860743967480475581481790219220119054344277642103559705159394656746576589850654579732429,5405885669839953320052634752518516642848021385258709365658413164507086,306399171608542276588767684802916348947916100281210304172091876753789491028407580147636902664435890068785082478436784100962439323833184208,169927083291413792299436434437464243926243424219953154399501071196927197672068249417660181014575270983544406073061858782056918993,2497274244606489872300572214563183314908438669144018,1392042666323261786516983270911707086243786131209856240845238001996767533868119714089663287300684172327363482069313482373952297873363,173989520246751739699170476962618580149345615983569379291191739054808809619137356579383775649018786342669027415506575300612960212,149240115776106900770289874484210709649196418105584485470927727603809731819513866695739335044002037804032537030720821068179406354225192611798,11403613522520160555147126955308704450509095986871142325004189712357519629219310393187432268058260633934649760444374682612123914022793175,169927083291413792299436434437464243926243424219953154399501071196927600215817782975795117916212238474877565247277840334235742168,169927083291413792299436434437464243926243424219953154399501300356474270996232088383110986258595010011137672810698603139629690841,169927083291413792299436434437464243926243424219953154399501300356473869212705115590146028625082774231144632415595832106838765531,1392042666323261786516983270911707086243786131209856240840712664790326114241032469645344790662853829412654118330145212093987503058908,169927083291413792299436434437464243926243424219953154400053494017021343281465593039103962800200495772972980711121936825228308445,11403613522520160555147126955308704450509095986871142324967118149962351494948027152233740410359231298413657097607449382310605352601759710,169927083291413792299436434437464243926243424219953154399501057710371444402695627257163477314837306519938111156999631708136517599,11403613522520160555147126955308704450509095986871142325004193331964493344434924925119009264087123311594272817527386017398419178096013280,169927083291413792299436434437464243926243424219953154399943039112235017995527555857408933771400479354346809919647395486036504545,4671454717448589931370296666741493970494361979189472080806080172202190503766987946877719059865362695430221791739805829769038245858,570163305192448742329713231004868840507061358169362783133932190299052516223741543460306551239799475348516709709291308569440227,169927083291413792299436434437464243926243424219953154400053467024163780706162032406973909208906215349712705960178980507216883684,2568159435720315112237213515895220977917028407176825853631370902042104765496097804252414385693608370472808993231696445776863755381267979415525,1392042666323261786516983270911707086243786131209856240840712775245227603329583102222627600737471888529505932438088181705024578105318,11403613522520160555147126955308704450509095986871142324996779018646331394358509925589934752006613247685318141440194690736618014463078375,11403613522520160555147126955308704450509095986871142324967127197213242076870051280946408935846085448044027249801138552443555386811854824,1392042666323261786516983270911707086243786131209856240840712775245227607749373873708849420070062826543856112846999995047476644130794,310487639432705065348107631222635006407004010322754827330062481200687755565857143037870012280724034107877227063426637046693729480743170027,271466437197747450394731173547138304041708270011306169508955993426586457385049043301989061054490736851007111951565404472824934380,1392042666323261786518787226884390615214240646481095853571312571604070831323668138052288401433489068830490167672916213131504550785005,37148398488913968902423892877431514848198084446436337561966577425920953011488869681459473606783527071900186106389419781067659200802799,38645640123739208926596236335020738122740986200012351377880544558501573957077088034837100149558528484543686957319180218356205634039793,319674148477344373554074134224119584704617587330593478081360526302405839339519684023010687149825819787669180910748308093057469628299718643,1359072559234311272195345909240343527269202040805036218736816118,4671454717448588700057603029419486980641739342408527017309194355936101931934832693117259639059034945321282916773174895100337172471,169927083291413792299436434437464243926243424219953154399501232958253509460570583250263489823014557013711002049633979325202149368,2967419107278430314271948121839390065537017,1392042666323261786516983270911707086243786131209856240845238002104612256045959822640021761635556101561192889521238972358460700733435,1392042666323261786516983270911707086243786131209856240842524124945712791047843329079873592732221746343683043281473187065023835516924,1392042666323261786516983270911707086243786131209856240842524124770450097634209501676791655594809089995321258314015263012434986774526,11403613522520160555147126955308704450509095986871142324996779019529862766534370692940767651069560575007697902273817018148669239297421311]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1971030515631367458896131438283369214972639252478786725292281927300131872087626929182540880690321936295292278041644569340528991517835089931035806650541442996288090298524003951776360512856901311706294467554896766167790407235824574659175178412194034771118914957824849696291208080853197011962598871140642486696566250668277024582230917681965493132751458718466798107102464789736340294246016794394117190960577629589234251001842726192963973466841074042080922571161365587443439318847309340290679841945121851573253548147357148937316802444158707045935633307193656156943692074947846862660557444277790001549887799360507337151876562588117366941889209397734541714629847363947879144613264085172047727940338695669610376422743676612912814424002191207310198889127010229891797400828962228802147309735243441904514264302676128629141455965948607857821778654322092272927821141407165607327537023731829314038069956821270204617582255584631596327176337040150315589604960492971178170949412549493623285978975978213882771673151164710567321100747185783495016638023843745820996736352347592837534205390188156590197874478825098804193530725605454726515555508238385916682256498371319747966091210514790089980658347630956525612364229035636980033358454623493263747696519125094295587301910915299039516854195048995993143035993197615589463729046329161099455460658007048825593765114258681011170832506521113952197477710267449689265404827412519353143375820371408737019043755492624699958311378899391336632505259113043747874663796633348319850323196382857029599914131511110661672946048985008794270872052303580566982674397171237850981943720215261473881358043973061604155129285397891600188759116217180951255414137901856884483716682355060698541130581970631057878110384556224238320716309395694565044355620298939032285257889908366411375500300201584589485803632076460928081538778979527483321985125459731941471595518735382192986153007169036395307804815185897458852588840753792008957117424161096520293217205012885379184396127474255271248761763860615410252911608863193193169580637979562085336608637251546605303868806724727635398587145434843327204360671523545498663557026072025696146299708019952860719637901206111730950748603634026923604828239294006865456518994199367585003436066509741690692632641819418352293365102596078142430195945493968821025629395972291426061709132683354774128576091602426218723085580704208423575610540318317292478988112097698664242868626837809895252594679680468413200252653149827603453792550100059485205385703476885501413378868032183977114473135155712447347983465270028691434286702512577670852672389134782077859804973035982489201560155385486869633201665129178781689955472862091133106442867281530149957949295434247465541516150008797572690510281130257312727235782409637326054972233622713831535424638397347512452931938577276017018682019261980199353366298621687145799486215194248818942572293003451860842318988547335390156098586489662444938532924481345885617134408584083704977955348380632623012188947323517894904994795922025992868173167979019613649460899973359234525606048840408453445713077113203261402757454697517053062612736567208062950918446349923481398735559146998845315623446206815709138413058750805561064476902649547810971172362415094174099910874001625313138158302677809283954959092739369762403684294412133017684309609163364788428243636734528712863524559886935986407008655445456141379306688)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [309095563882535847914653692398833331227486986300637937922550738313366306511875059871569239660732911658575068731125767,173989520337549969491949456887313996800905338950644529508305188778272679789900606059614650548554856503857838324344412756993224715,316585083893671599526676368056489886701494158950501182487597421023576312492273922597574905892530506655004392247204580333448796564785049613,2568159390276253409152244792173130106164114520184842441268984705914533502254372341745135419186916463630780429763308229405670017545182461931544,2593465007256957743322532807118765151858640150122505686938398028556449878925125243031403285050402229157996181384520659229306641160016746360881,41540920376476375157551600863391795,170604913767256983079038663828561631668754634471649872410909663315166164417764956804259363987861185639044673345621910974342737976,646596467227676888509472781251718327046239421809307711,581468334650778104145812609368942451075332177411848312202180700202659550380353008385473818813799207781962985728890993406750784,32453905642401136733859847690498114,38268557045338848717785470293946318606289813333520155285963408770680329795911759744346739363116735559764827634640847207861357799125064,9635038185530829629741935356428173124322472022,11403657894035491632389876749028877981256772013291059672007267190537905332654235237296079690067733267435265371722905361826078525120163947,11098627947611641054634993162186707535753307047577503048393732927619,564773715973143547865179993215242306118817902960464199992315213428561923685566760696848898085255343116346321272983710324601194,20743052159596410192847096208295368856042147498529065930888843422491114323847498856646292189348687937360989804928735964672365,169927083291413792299436434437464243926243424219953154399501300358120177337170069917801207372091241106572058401065182084227772782,156866754053535973918000015406222684554,546034762331604668467948163465734890295260843288937476722024296557649662748226572980765146426193142772753356515478432596996491,310497809583789257872930137518981406757270723305576125191522399464947024578342289049754817305341437306510340840176679608140200515842716047,21245665339448997833298188755916924124025980109803566587399356832074473774781591124152587167289897823968094752460575147718834710447642581043098000,546034762331604668467948161004710669543035193155325283565404695763161267796328216489807908258440113092003536627180459033473461,2593465007256957743322532807118765151858640150122505686938398028556449878911638687277594471004701853925966981858519570540620929685073220972982,546034762331604668467948161004710669543035193155325283565404695763161267796327120363579910081251460328378999414915717084066270,2518209079780223777354901797946456741449548622044970507285016441831607452150984406105441154694782085997479082832492635358724343743366840824305,21040812193215832128005321027934933206418704986848726959596615633565281414649349747275431951274790381412659011543417060749294240035284251712795135]
def s17 := Replay.carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1626114589572309270330113164960073892391760243092040192468939453717512078560333926902620556874997858052233248179137081941970493304888036838582894240593838616788535557022101617413460916921580131231015835548419391842859141564255785993570927891352157540042920941323155587457258914877790645398600882086555265255792587818291469036139191634796206306813160004564581352224337108540522407317070153446286332762424011243631451847045384597221655476014742030539230652339167528566363765401730458908529356382524594784269566650017022236433438944404019577626364550973469928042768129597955546573373198159213384864014593570617021691344303205536057905792711134515620968627687570448642232139961534241655662275015185268454041538251750160571350104499468825341409660236207514738395618647738239278786485442558692670160726445307782802043879926995478670311976004744815563238982600892485912962837704319402757931067481559020167192598413574511935759776435013342787505704045380095304281634358380726202540146884889677775568398129059710456212749942324268271984352034478788017064577178956113691770124056399378598116190679523724736980122766669058252875214590304568215990248528056780786550228934161471596038024177760033847123313885667363222919729513593140516427597425632265158685984602093830331008612135571271915770447642130982511010460097773357290793472513815050623552839888443219977279412231169758026663847545093756097370133003765445884700112543842639659333759850523544268801480450882186309480030756049969264690870094540897183498669715434565668230623787842885406710352727748503674515354150946697714608117308059005752700458970193972350982666455814602909537594661415936842956416865222131691413162905764076047187093078056491910750565931745673381060860842514196161477570812191618179061556451679101160497201429016054779574058656706100048767929541879853361207339602828493621833284373711580578255677444921055367448374548156694867992025050060086457664203218463976842601285590146147983189961245266991174626569269407271321260921995361364235561672264031614451327352113677899405793511423478234432657197087747806104577418370390153267706988771573852679745044485377263673403877974316359106562379485541532057381677822123926428339157941072235122511708031227677580809721167486345863003967125534145760278843234498890408186671390183688098955636948488350868966616962399474919797488186731099852843440137323127026090845373335262555629942162876084696298546176399670597302913300265180413686418303223089660142860760411662922539079662641495632739775761493751836372215707433517500235447348677846385097210723989147877290281528293480980450180728886392790397712783912010017815468465752456063577483834844273723141803283990373317214486669258313712439616471107517818106188325599110396612584154170225663072366702482525586889791568876220625417729570531706681943670472225072072323773183093111301765140328813027570416910958747282431257075086270922184074221648456033609219442908)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [316585083893671599526676368056489886701494158950501182487597415594386337076941702278274080015370734001063957354753147194210927931249766948,38645640123739208926596236335020738122740986200012351377880544558501573957077088034848426831849333379221011797844167957055262123209352,11419032455900392726435509867974470083201479305,8136552010947535462199869126036373787349526816379488416554601224120034779025134617093599768621029057219639681956819599,8244907527987620280033636486311768725313496099373268394891459030981710513896751946274989000821962575231857908930163344,281815078301197519606194828370069697170,20743052160828174155281064869051617982787914102821408804951673737713298898457496682598835300369441647550076432270258478363283,169927083291413792299436434437464243926243424219953154399501057710366623318840639380736253220142980045108499351093556891028140712,11403613522520160555147126955308704450509095986871142324981957631223954921344292839416031960490416514282450564410049066475164000462156460,1392042666323261786516983270911707086243786131209856240844333376299589480750759178405226058944373833029379506203289872649435983491757,69610099754461367603095954120321546250258744762979841332084758819656988010968350261251894667249097967470550049412064850695,11403613522520160555147126955308704450509095986871142324967134434550103233778212315929840260541861157827574471521436381235546297366328074,21040760921058183482723781832642080925051766154656508237729744159768269757067722995856943531618492114930020208632730281017490056117203175242576651,11403613522520160555147126955308704450509095986871142325004189712357438749379308941268048267012999575042628849011107060894680603192046395,1392042666323261786516983270911707086243786131209856240845238001996764241854570615524044754564242399098783780929295731089723516629913,570245997723576637431341085463956698242561477279714775048124981205286834532728944208943438387978131873863053797811520849163195,570245997723575434739008124769029079279450384675756155548725282600254686113116171548809448694534078640756120881329581454373826,570245997723575434739008124768628549110676885241171545685270818576291233657920348712723052938585501797297071181644737242313689,38268557045338778105693572207823078732260003247920628763402966757954167782472802581309348027490321270103725212525456240676577636103161,313496019315415270241841743526486660974673946606965790829797103681160542474017198746119106673625043978180546488255303870354372807343846399]
def s18 := Replay.carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1426580888654660773677616259584700357135360070592329584754092378559388766706406732832297113165717252175594623655326557170874511954106665926192581000460424286734611337247108485559877155019401536421011024693980850355437403731803390948772779230919235561750867601030489276225957197198240443903203819225560716667662398510351362226614173853518106972435185190331480075018603230558118656522215530212146851609704229930032313278769942681725940495803882493822179375156858197854777278011512787949566160448117163939268260315617387130178870313043827554668536418578693159525474547944221965639584600550702975333915648699817209883227426269008345706528499027185774067642791587456148203388608003324263985890409622392506078051606004417768914363767988772751775693004598704372021970726545397323619190153182622687924748855930415604910686858285865184638688856703238429760150260391689082634199936272048780831553142787388930118016438612570087741543935844477837880833926437011017505537957970634419946003445395911245282148143273528487378144614864090745874378256253117181298134468221876168538045782506470255537998655961334142209142729006477649203537617675375490468467302988024538161665591179170840516410477880223465734147910574760460307690794023688153324596969654241227315157635309352992991592251098587391776192262895305399007557700588772854230054966698485998682918565691248130885697768434958512488428076261435822156264066834532235382902217061267083030169250803800674271106919384060698002337826699268205076204299936636728519222714481804870317053709956834816559264853818633828350410349101659429133009517514078070383548209065822906996717001273612130282878494373391788128598075042255813295261954563717403505579651091745730256911235025541247074656181662353204922102675848533419351195613026189071384976636180981266313886930697205517521594018428085473559328598558850025025840062377902205381650209298988153933821841171701439267117703757453193840317692265021883603074169016642154148706700767654369284405395178987423853429705859439153675539588492919751946635835251774975595644225685206110132317438160774773176217860873248941305999120903145381755060954878284298228432203069610189645729320562028318565706118973146363761069774405948834867703523478984774996943245436969611376360078288060230174984355619526555028463610461740680942773710280039107336932619674766939652845560318636549956931572179232662958049574243532362890552841775838460680172799954317390764883158641755130555402047072978210664665763926403773665156017847966413927636157178884658619334703208449272384080733059951301335057305292112871499434411483091737153402629602432510608250589938016345758132716573967769474777542462339995852817225785232487856972635200647796284178443749438231962315859491603794353324035342357697085868840777200189684390118040123057157752565614793668845114421656079242904303354791471056625039089686826850789502385140337555418135021118605013)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [1392042666323261786516983270911707086243786131209856240840713769096701547398119322911420800063638632376918286505819412096871443837956,11403613522520160555147126955308704450509095986871142325004189712357438749379308450836547557816464981055462463630774744324349863277999312,11403613522520160555147126955308704450509095986871142325004189713240983609756829588573862400461310863278474701619087932785671229969380646,20743132870912616694822421321130383114462842083032336944610992197905836953240902125387586012061421331957949635399530252973437,44786095939412741942783306151867776,136261529380916660499029132982746330508,36997412984051461460904276283078057,20743052160828174155281064869051617982787914102821408804951673737713298898457496682598835300369441647550076432270258478364084,70981920002195184581986514293057399694696486867155747849798049093372999389243728505841523009567195901204646814982313457097,2532110859325733666116843048131242649415573391774825987461535648679947554739960621829104575054929313039318875967146014189,4717485366667383902172392130739836196623655541993695236557683581013708759231173027245333432508486808975561125905932742636616136174,20743132870913819203711330019625386854213945790048582409879236597107980970540998993910620382093248904384741240531673354974704,553471641980494965206157205212375973582409500286220929496515322586855694662433206037261267710908841063953877568130415564273137,557272713801038894650130718507204371241353167300090280396217018591364377630826309725695838318205604396877744157415827753252338,2532110859325733666118756892515427784849399331223553906156219671515128346019762334895942270083322436402435004686164669939,2532110859325733668359868666396221377859574425683946697631210899644086140884769998485094739193510240809751723177310008820,553471641980494965206157205212342578414613472721322644597899539241283416889587446678368338159362479252394587565786769781798389,8332330729235870530785880606533962368443516770879613604685969306972380709077261382319064404074988481809897614783657462,2532110859325733681798337119463046641204228109094612366361083883051983352476957060264200343580003162169441212290851517943,37397938761384842239785949952156350456194589516093233919053828636797036363462984565595581674195302609765917022549680941998560394720760,2532110859325733666116569641790644772925026828996436284790866502084235131390994905312383817286029668531696368579218879994,11419337383464976505468714573686573375771751935]
def s19 := Replay.carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 4191730173579052616613850136357120172519114826853722575787436763989656507790444922355130746821221139104684946766039630485271661630479664508737203144172535473553648177026823746615867521470376235568758068352737381450420719476067976721264431589244757856143475521263022952747509655286159238780229422535478354175116727776131669507258595496431913847143780879542439562072488458451619232974428442601485695777818644464746704454190631963917017603373838880014193367209897623997378326355333369279094532560495457911093350457419215286220429341902422230683123199904567841375873530598335237684716246217055822497039049268598147305407419383238437923664403874758621185144503591594263051846616879741520267559484581500524876238245133360077362383016914564252043435708557612734441680583299981914437513744750827085965118479211141741993635939514667533711636776691499878835713653995536570018486862418568025292645185039221336561455766555054886529684384500687111947839155949037045268038877547041423110458279028575885633759859850545854028571313896142174272699444884718407131132500776991431455893182246254976226608263336972018152056318282126192037010434225095375831454001705223032642127666200091106037386618919719178743075932508144646134070048778371173135233846628097658332015565243844665263993118214601854287227321167173596930577761697104893910348952562098027621535836153659434642424533436119240699839492700646275023878547057192884118241096338483295771439740462163525112372858212557808677946559725021070421703944638997869164713556533938654141799164248290752192073746754976590518449609407267237295564417588838572901562193917165869772006596273738457258372791138529873061288443182627158058940898131805000411994387573042978711260503893746820271237971944565388195810336389295931316682785819121088698617001342440351821290646259837862281947160015864341326694208877615330457480826034785226867427650088653801612887906656638175419978626788826092817642456263907402149592171661656317954352414161428294197967604978200544050519442876069914173800798707468023888960693514072562325631518885390226060717939761498975881505814369552058963363560568897728624731866416596890160775804115782121497115321498114376394893686058532459951292873908852395529485447018600864238219559461204869830163832815894389583818254622364496362531159798548357659067783197727287343411889681862434482786529969804822968300375810725717789866887977021455296570834155352427683035904468375636660283605618496411669848666114596804252053077572538574288134704135422287823793111529317556345444556170926082409842030004904287522189340395733101720263427160738672054291281543376088565828125614013586323283505977900131980287132816828674772129897646342412845913976348346938145966791121462148543742662154921591231154628734488967553076901030090484283433005096755237765266882295890259920737226955966191359802139975197860963349490311663801275059394382266084978649101922427463255871188502209158333508010287309103877534395779810275239023402198388196046175425529515114811531140652721159706)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [37731392075504864247345356717536600560657028373679623278636143293233210960625836553786987293977393071001958463404]
def s20 := Replay.carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 429 s19 13824 (Replay.Compact.unpack 429 13824 33248351072999658685769451200874933778383905957670068678807933716026928068188780554747480387260750623885153367428062400731462316707267963938616875725982287056694028727726040632474434608710390777791212674704459088155265539994191262374087869711380790359824947955280960231445927717539701531342698927366717878437815978722572677646035966743097456647757878211011432842004953047267890602948046330631329608141382955153473329634098701558913673229412365971090907828997308646893510516020744437750990160831145477011342840234549074075844262070988892369012583608087898883742430085474086896826470175378896185668383359103597193280961675628787472480701747329810555433054513602259555633458912290494464671601674657000717283086385087345950790974736244797237280045818364364453749324235949017790153938272069297323726501005527179463938431955983930886247247040400344858239173376568413572568585241990913121578087220743007584905873979587200987641083633907346723506390755818564124660892196941984753359099919655382710489305624174333416040935263202156174988834021576097266658706607040208674749503264337149592504408177067329082405667222906025176855458074678538701385013263454830792682507643295320002328750955131240102763086122172377851503067511482958970901448189732766363871008421451799887763413301300604319087220849113603466371526121086729878904106958874112188118262366755381457765628949214978499657264601641291503088484266896642863040681363686674870306302185618929049589738692299822982050876553110083780446254385150684513488676604507623010182981296292989958610996789843418257873382412470967043423512253532332682983202540312494643894392858124202418866735861715004981400877551628674845846988476285255796451386423602540542397210939123690478003852498642330535658369494077024918873428351049187522580833027603711795637633333235300145696099482865313820642328712231081201980239728298559331344110152948878378955446131004515907343199598890288564717726272201419148998298810517919294487335524420901366261333946093291132123234289416569661025755720915920941127329201257251360061451145282759409529066006118732068345162245963375265803105533978285326392890292280091991555248587611675115428549926459686362635534120781664750318202280221454569922134452046761947652758128983493064896035679749912164473208844521656311216734263924377348958770364593651288901280131899031670757647192682525046568939988000082487231135767828020968400571875678313341814204995154629113960816669243443251453335110474268062925969377777231375155664588115632)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3620269878370480917692427983296567183853872187243301677343504515110881198696 := by
  have h := step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))) 14252
  rw [show get s20 14252 = 3620269878370480917692427983296567183853872187243301677343504515110881198696 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3620269878370480917692427983296567183853872187243301677343504515110881198696)
    (b1 : f 1 = true)
    (b2 : f 2 = true)
    (b3 : f 3 = false)
    (b4 : f 4 = true)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b15 : f 15 = false)
    (b22 : f 22 = true)
    (b26 : f 26 = true)
    (b29 : f 29 = false)
    (b33 : f 33 = false)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b67 : f 67 = true)
    (b72 : f 72 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b78 : f 78 = false)
    (b79 : f 79 = true)
    (b86 : f 86 = true)
    (b90 : f 90 = true)
    (b102 : f 102 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b120 : f 120 = false)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3620269878370480917692427983296567183853872187243301677343504515110881198696 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3620269878370480917692427983296567183853872187243301677343504515110881198696 : Nat).testBit z.val → z.val=3 ∨ z.val=5 ∨ z.val=6 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=30 ∨ z.val=45 ∨ z.val=53 ∨ z.val=58 ∨ z.val=66 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=131 ∨ z.val=135 ∨ z.val=145 ∨ z.val=153 ∨ z.val=155 ∨ z.val=156 ∨ z.val=159 ∨ z.val=173 ∨ z.val=181 ∨ z.val=205 ∨ z.val=224 ∨ z.val=227 ∨ z.val=240 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b3,b4,b12,b13,b15,b22,b26,b29,b33,b49,b51,b61,b65,b67,b72,b76,b77,b78,b79,b86,b90,b102,b112,b113,b120,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have b15 : plus l z d 15 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j9.mp (eq.mp a))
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
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ (∃ i,(z i).2.val=32 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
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
  have b67 : plus l z d 67 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j10.mpr trivial)
  have b72 : plus l z d 72 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 72 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 7 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j14.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => j12.mp (eq.mp a))
  have b79 : plus l z d 79 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 79 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j11.mpr trivial)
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
  have b112 : plus l z d 112 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 112 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j6.mp (eq.mp a))
  have b113 : plus l z d 113 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 48 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 48 1) (portPin (p:=z) (d:=d) (t:=l) hp 48 1 ins (by decide))
  have b120 : plus l z d 120 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ (∃ i,(z i).2.val=55 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j15.mp (eq.mp a))
  have b125 : plus l z d 125 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 60 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 60 1) (portPin (p:=z) (d:=d) (t:=l) hp 60 1 ins (by decide))
  exact block27 (plus l z d) result b1 b2 b3 b4 b12 b13 b15 b22 b26 b29 b33 b49 b51 b61 b65 b67 b72 b76 b77 b78 b79 b86 b90 b102 b112 b113 b120 b125
