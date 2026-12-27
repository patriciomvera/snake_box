import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1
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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4588025))) (.fork (.fork (leaf 46734412128261) (leaf 4440547)) (.fork (leaf 4489617) (leaf 101716973625397)))) (.fork (.fork (leaf 39729766433) (.fork (leaf 138003676356763) (leaf 83022725570691))) (.fork (.fork (leaf 466329117457) (leaf 85214231748627)) (.fork (leaf 16084282273381965851) (leaf 128108474212521))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 119307817394327) (.fork (leaf 56007327) (leaf 871577492225609516479488327712))) (.fork (.fork (leaf 44562194537) (leaf 68723570810925)) (.fork (leaf 57842559) (leaf 130303738880045)))) (.fork (.fork (leaf 52615184480) (.fork (leaf 131407143526599) (leaf 55597677))) (.fork (.fork (leaf 130306960629837) (leaf 68727329300533)) (.fork (leaf 1228109365533442170262822191216) (leaf 470490374939))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩,⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(monoC true 16 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(incC true 26 52 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 97318524526761) (.fork (leaf 136903762043033) (leaf 107211444477955))) (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 16404059292234702979)) (.fork (leaf 139104396091565) (leaf 86322065858587)))) (.fork (.fork (leaf 140200551768223) (.fork (leaf 54516201) (leaf 132505178595529))) (.fork (.fork (leaf 72018749857795) (leaf 95119232770093)) (.fork (leaf 138005018271867) (leaf 130303738617901))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 125908377247941) (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676))) (.fork (.fork (leaf 52232641437727) (leaf 41206341687)) (.fork (leaf 139103053717661) (leaf 4538759)))) (.fork (.fork (leaf 434381398715) (.fork (leaf 105014166282395) (leaf 57236277))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 87421576536091)) (.fork (leaf 59930162339885) (leaf 1010224360840220446634527490072))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (bothC h 26 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 2 4 2 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(monoC true 25 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56318661) (.fork (leaf 103915996946589) (leaf 113811198713999))) (.fork (.fork (leaf 124806583574659) (leaf 475457037097)) (.fork (leaf 4588029) (leaf 54225993848)))) (.fork (.fork (leaf 55794309) (.fork (leaf 43433863667727) (leaf 4407735))) (.fork (.fork (leaf 53332555800657) (leaf 43219853397)) (.fork (leaf 440421933773) (leaf 4489677))))) :=
  ⟨⟨⟨(monoC true 20 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 59 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 17 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (bothC h 41 (by decide)) (by decide +kernel))⟩,⟨(incC true 6 13 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 827006209981051255051862458382) (.fork (leaf 138005018599635) (leaf 472101184289))) (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 38118957065)) (.fork (leaf 4473219) (leaf 4538825)))) (.fork (.fork (leaf 120409073868827) (.fork (leaf 56728311) (leaf 46732801187861))) (.fork (.fork (leaf 4399639) (leaf 125909316427875)) (.fork (leaf 54860307) (leaf 95119231787051))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(incC true 27 55 8 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bothC h 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 58384713) (leaf 4440491))) (.fork (.fork (leaf 53332555800661) (leaf 139105066770555)) (.fork (leaf 4391291) (leaf 124807926014083)))) (.fork (.fork (leaf 85222285795459) (.fork (leaf 452503003883) (leaf 69825498701911))) (.fork (.fork (leaf 109412615250051) (leaf 4489629)) (.fork (leaf 467537224469) (leaf 119307817394325))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),⟨(endC h 35 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 460020114175) (.fork (leaf 673) (leaf 54139323))) (.fork (.fork (leaf 140204444672183) (leaf 4522401)) (.fork (leaf 89618989211651) (leaf 4506029)))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 1005271996146404660473263865878)) (.fork (leaf 455724622579) (leaf 42817151055))) (.fork (.fork (leaf 88520954880137) (leaf 53598585)) (.fork (leaf 1138971334737397541162416439372) (leaf 4506097))))) :=
  ⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(monoC true 8 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 17, 65, 81] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 7 (by decide +kernel)),(carry (bothC h 38 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(monoC true 5 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 470893077275) (.fork (leaf 132503030833321) (leaf 136903762026649))) (.fork (.fork (leaf 107213323526147) (leaf 102815008776219)) (.fork (leaf 4563499) (leaf 54696447)))) (.fork (.fork (leaf 132505178579145) (.fork (leaf 4489723) (leaf 1158785629363652716748094996564))) (.fork (.fork (leaf 119311307448517) (leaf 51809779796)) (.fork (leaf 56630687899719) (leaf 4588005))))) :=
  ⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 11 5 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (missingC h 41 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55450203) (.fork (leaf 42334217805837) (leaf 42145980485))) (.fork (.fork (leaf 110511187370119) (leaf 435992208065)) (.fork (leaf 114912723574861) (leaf 57285435)))) (.fork (.fork (leaf 4407727) (.fork (leaf 62125695672337) (leaf 119311441764505))) (.fork (.fork (leaf 4456857) (leaf 56367819)) (.fork (leaf 124801751244899) (leaf 54352341))))) :=
  ⟨⟨⟨(monoC true 15 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bothC h 33 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(incC true 3 7 3 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(monoC true 25 9 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(monoC true 20 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),(monoC true 9 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4587983) (.fork (leaf 100616656707719) (leaf 476933612333))) (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 15976165094388424707)) (.fork (leaf 43756789853) (leaf 94018647187587)))) (.fork (.fork (leaf 53926305) (.fork (leaf 139104664330421) (leaf 4571523))) (.fork (.fork (leaf 4538779) (leaf 48453926946)) (.fork (leaf 129207851573347) (leaf 990414902064831194602836918288))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(incC true 30 61 11 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 7 2 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 16 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 450892194535) (.fork (leaf 1049843277505555235159850156072) (leaf 58384741))) (.fork (.fork (leaf 4571561) (leaf 841863304062557166928214507540)) (.fork (leaf 139105067229307) (leaf 95111044505613)))) (.fork (.fork (leaf 1153833264669805403740172337234) (.fork (leaf 49796268086) (leaf 4538769))) (.fork (.fork (leaf 55220799) (leaf 4227337)) (.fork (leaf 134702591025205) (leaf 40132468775))))) :=
  ⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 49 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bothC h 18 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138003407790235) (.fork (leaf 4407791) (leaf 1020129090227928585098253926428))) (.fork (.fork (leaf 57056031) (leaf 1163737993836125587323841855574)) (.fork (leaf 136905372803241) (leaf 136901614280873)))) (.fork (.fork (leaf 871577491081897872010833952800) (.fork (leaf 44964896879) (leaf 35738356211743))) (.fork (.fork (leaf 44535523156041) (leaf 4424097)) (.fork (leaf 4424109) (leaf 4440533))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 135805190037703) (.fork (leaf 55614063) (leaf 42682916941))) (.fork (.fork (leaf 53565813) (leaf 1138976170883397857448144502860)) (.fork (leaf 4424177) (leaf 88521357598865)))) (.fork (.fork (leaf 57465681) (.fork (leaf 132503030849709) (leaf 67626206978075))) (.fork (.fork (leaf 107211712913411) (leaf 703197093815532109814848192524)) (.fork (leaf 1129066605497276867736515969096) (leaf 69826438291535))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),⟨(monoC true 16 6 (by decide)),(carry (bothC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 26 9 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16480603444543774819) (.fork (leaf 130307497500845) (leaf 120407060602907))) (.fork (.fork (leaf 56548065) (leaf 1104319288916514748262704726078)) (.fork (leaf 54663675) (leaf 4276601)))) (.fork (.fork (leaf 72022507954179) (.fork (leaf 130303739125805) (leaf 1252872095844639916863203786938))) (.fork (.fork (leaf 4243837) (leaf 51407077454)) (.fork (leaf 4473317) (leaf 623))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (missingC h 38 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 92918464454791) (.fork (leaf 53205321) (leaf 53330676293661))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 1010214688548219814063071363096)) (.fork (leaf 461496689413) (leaf 42686259806)))) (.fork (.fork (.fork (leaf 444985893593) (leaf 100617059377319)) (.fork (leaf 58203051) (leaf 131403384971431))) (.fork (.fork (leaf 132506789404841) (leaf 457201197817)) (.fork (leaf 4522423) (leaf 647))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(incC true 17 35 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55528894341157) (.fork (leaf 4587981) (leaf 136905641205941))) (.fork (.fork (leaf 106113677861009) (leaf 57662313)) (.fork (leaf 4530727) (leaf 140203907735727)))) (.fork (.fork (leaf 4440475) (.fork (leaf 464852542219) (leaf 99515801968661))) (.fork (.fork (leaf 48051224604) (leaf 127008828317795)) (.fork (leaf 990414902064898750246514917392) (leaf 137997233119323))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(monoC true 27 10 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),⟨(incC true 22 44 9 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1049843277800734667185862017064) (leaf 58384725))) (.fork (.fork (leaf 140204578660475) (leaf 4522451)) (.fork (leaf 117111747322053) (leaf 61029808365639)))) (.fork (.fork (leaf 50601672770) (.fork (leaf 99516339658901) (leaf 1079557465668652625655670014100))) (.fork (.fork (leaf 53332689936415) (leaf 4972718)) (.fork (leaf 53008689) (leaf 53330676293663))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 41 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (dblC h 22 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 911196409186092210184164016208) (.fork (leaf 4571549) (leaf 57105189))) (.fork (.fork (leaf 35737416622125) (leaf 4407767)) (.fork (leaf 68727060930605) (leaf 15940171481205268579)))) (.fork (.fork (leaf 56187573) (.fork (leaf 138001260109979) (leaf 45636067449))) (.fork (.fork (leaf 113809185431687) (leaf 443643552467)) (.fork (leaf 1143928535577249675705230868558) (leaf 124805644050563))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(monoC true 24 9 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 19 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(carry (bothC h 59 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(incC true 8 16 5 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58022805) (.fork (leaf 4489725) (leaf 127007083520135))) (.fork (.fork (leaf 53823291506) (leaf 641)) (.fork (leaf 69827109511271) (leaf 4588017)))) (.fork (.fork (leaf 88521223381137) (.fork (leaf 132503030833297) (leaf 4432411))) (.fork (.fork (leaf 4456905) (leaf 120406926319643)) (.fork (leaf 464449839883) (leaf 129207986053219))))) :=
  ⟨⟨⟨(monoC true 29 10 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 448207512287) (.fork (leaf 137997098901619) (leaf 130303739076653))) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 52212482138)) (.fork (leaf 631) (leaf 110511187435657)))) (.fork (.fork (leaf 437334549187) (.fork (leaf 121509793800269) (leaf 68727597867061))) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 76425118900227)) (.fork (leaf 69826572574823) (leaf 16516663028424859803))))) :=
  ⟨⟨⟨(incC true 11 22 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (missingC h 44 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 4 8 2 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4260169) (.fork (leaf 4538777) (leaf 105015642808479))) (.fork (.fork (leaf 124801482776611) (leaf 58399683)) (.fork (leaf 11545476112387) (leaf 53332287348809)))) (.fork (.fork (leaf 140204578824383) (.fork (leaf 132506789388457) (leaf 136901614297269))) (.fork (.fork (leaf 655) (leaf 112711552868493)) (.fork (leaf 53959077) (leaf 1030033819615609698666218127392))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel)),(monoC true 31 11 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 99517816021045) (.fork (leaf 583) (leaf 1223161534422098876556561989742))) (.fork (.fork (leaf 88521223397517) (leaf 56908557)) (.fork (leaf 48856629288) (leaf 133605897822307)))) (.fork (.fork (leaf 55073325) (.fork (leaf 935920755438411884356153589818) (leaf 4497955))) (.fork (.fork (leaf 4424105) (leaf 58384761)) (.fork (leaf 4555177) (leaf 140204713140347))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(monoC true 23 8 (by decide))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 13 6 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(endC h 59 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506001) (.fork (leaf 101716973494325) (leaf 593))) (.fork (.fork (leaf 138003407855771) (leaf 91818818592899)) (.fork (leaf 1223161534459014884902752075886) (leaf 4432411)))) (.fork (.fork (.fork (leaf 85214231748619) (leaf 16079778123998781467)) (.fork (leaf 136905372803273) (leaf 101716973658265))) (.fork (.fork (leaf 871577492225609516479488393248) (leaf 665)) (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4424149) (.fork (leaf 66527500755017) (leaf 52883652708))) (.fork (.fork (leaf 455456154355) (leaf 437603017411)) (.fork (leaf 68727329169461) (leaf 1228113899115955198964373258352)))) (.fork (.fork (leaf 57449295) (.fork (leaf 80823433846787) (leaf 1129071441495703231432567619656))) (.fork (.fork (leaf 132507057627309) (leaf 86322065793051)) (.fork (leaf 56531679) (leaf 54532587))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (missingC h 49 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 5 (by decide +kernel)),(incC true 4 8 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 26 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(monoC true 10 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1044890913106887354177939357734) (.fork (leaf 72019286728707) (leaf 103915460059181))) (.fork (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068)) (.fork (leaf 55401045) (leaf 4522421)))) (.fork (.fork (leaf 69825364418591) (.fork (leaf 615) (leaf 139103053652125))) (.fork (.fork (leaf 114912724033613) (leaf 122606352326811)) (.fork (leaf 1064700371365736244199323451438) (leaf 68726792233005))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16516627844052246619) (.fork (leaf 139100905971885) (leaf 124801482793059))) (.fork (.fork (leaf 5014110) (leaf 54303183)) (.fork (leaf 4407759) (leaf 53331750395977)))) (.fork (.fork (leaf 99517413531813) (.fork (leaf 58186665) (leaf 54494462076))) (.fork (.fork (leaf 457066963705) (leaf 645)) (.fork (leaf 53778831) (leaf 4506061))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),⟨(monoC true 30 9 (by decide)),(carry (missingC h 61 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 17 35 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 66528440279095) (.fork (leaf 827006209981051255601953816590) (leaf 138005018599603))) (.fork (.fork (leaf 57645927) (leaf 4407731)) (.fork (leaf 68725718556749) (leaf 569)))) (.fork (.fork (.fork (leaf 52229017165851) (leaf 4587977)) (.fork (leaf 132507192058031) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 464718308107) (leaf 46732801122309)) (.fork (leaf 54876693) (leaf 137997233119347))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 27 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 48934106603603) (.fork (leaf 140204578857083) (leaf 124808194449539))) (.fork (.fork (leaf 98416693764227) (leaf 55253571)) (.fork (leaf 53332690001951) (leaf 40669405231)))) (.fork (.fork (leaf 965653078595662189055595044870) (.fork (leaf 52822711) (leaf 35736342749201))) (.fork (.fork (leaf 4522397) (leaf 57088803)) (.fork (leaf 66526426865737) (leaf 16408510665058967587))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(monoC true 14 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel)),(carry (bothC h 22 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel)),⟨(incC true 1 2 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel)),(monoC true 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56171187) (.fork (leaf 138001394393243) (leaf 45501833335))) (.fork (.fork (leaf 69823350956063) (leaf 443509318355)) (.fork (leaf 1143928535060736335292688089166) (leaf 53331750412361)))) (.fork (.fork (leaf 58006419) (.fork (leaf 107211175518211) (leaf 4555181))) (.fork (.fork (leaf 4440573) (leaf 4587989)) (.fork (leaf 69827243532351) (leaf 1084509830362490931464203714614))))) :=
  ⟨⟨⟨(monoC true 19 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel)),(carry (bothC h 58 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel)),(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 29 9 (by decide)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 639) (.fork (leaf 1138976170883411369896697167948) (leaf 4530727))) (.fork (.fork (leaf 53332555767885) (leaf 955748349207967563039883952259)) (.fork (leaf 136904835801289) (leaf 16480616639220310139)))) (.fork (.fork (leaf 120407194820635) (.fork (leaf 45631544647683) (leaf 4407743))) (.fork (.fork (leaf 46843117578) (leaf 448073278175)) (.fork (leaf 114912724066449) (leaf 4391289))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(incC true 11 22 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407719) (.fork (leaf 130304007577645) (leaf 4522491))) (.fork (.fork (leaf 1158785629363639204299945443412) (leaf 4358525)) (.fork (leaf 51944013910) (leaf 87421443301511)))) (.fork (.fork (.fork (leaf 629) (leaf 110512261111943)) (.fork (leaf 53330676293649) (leaf 4456879))) (.fork (.fork (leaf 138004616012003) (leaf 4473241)) (.fork (leaf 461765157637) (leaf 124802288115811))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 445254361817) (.fork (leaf 931005867666333555936184696888) (leaf 62128917192777))) (.fork (.fork (leaf 4407799) (leaf 58383297)) (.fork (leaf 66526426882133) (leaf 85214231765019)))) (.fork (.fork (leaf 15971660945005240323) (.fork (leaf 136905372803301) (leaf 55958169))) (.fork (.fork (leaf 101717107974313) (leaf 653)) (.fork (leaf 53942691) (leaf 134705544077493))))) :=
  ⟨⟨⟨(incC true 9 19 6 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel)),(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel)),(monoC true 18 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 7 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 653673446877058986333161201670) (.fork (leaf 99513654485013) (leaf 4596271))) (.fork (.fork (leaf 52231030431771) (leaf 4571547)) (.fork (leaf 56892171) (leaf 42336097181701)))) (.fork (.fork (leaf 129207851311203) (.fork (leaf 55056939) (leaf 137996964552795))) (.fork (.fork (leaf 4456953) (leaf 1049843277800734667185996464168)) (.fork (leaf 1054795642494563965795006758954) (leaf 841863303177095435342177665044))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel)),⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139105067163771) (.fork (leaf 95115071070253) (leaf 4596271))) (.fork (.fork (leaf 4571537) (leaf 452368769771)) (.fork (leaf 103915996749877) (leaf 599)))) (.fork (.fork (leaf 91819355463811) (.fork (leaf 112707257376845) (leaf 4424093))) (.fork (.fork (leaf 53332287332425) (leaf 85218258313243)) (.fork (leaf 132506789159081) (leaf 56138415))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel)),(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel)),(monoC true 19 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136901614280857) (.fork (leaf 871577492225609516479488393296) (leaf 671))) (.fork (.fork (leaf 69823350956087) (leaf 54122937)) (.fork (leaf 53331750412365) (leaf 473980461859)))) (.fork (.fork (leaf 4440493) (.fork (leaf 4473301) (leaf 455590388467))) (.fork (.fork (leaf 5218380) (leaf 53582199)) (.fork (leaf 1138976170883411369896696709196) (leaf 4456945))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel)),(monoC true 8 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 470758843163) (.fork (leaf 89620063739907) (leaf 1129071441495734758279361364040))) (.fork (.fork (leaf 69826438291503) (leaf 16476099295160590435)) (.fork (leaf 44535523156043) (leaf 139104127393965)))) (.fork (.fork (leaf 87421577486363) (.fork (leaf 463241732871) (leaf 125909315919971))) (.fork (.fork (leaf 54680061) (leaf 4301323)) (.fork (leaf 58384669) (leaf 4407803))))) :=
  ⟨⟨⟨(incC true 26 52 9 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel)),⟨(incC true 21 42 8 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 4 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(endC h 13 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4268551) (.fork (leaf 56630151028807) (leaf 4506085))) (.fork (.fork (leaf 55433817) (leaf 41877512257)) (.fork (leaf 110510650499207) (leaf 435857973953)))) (.fork (.fork (leaf 121510062301261) (.fork (leaf 57269049) (leaf 35737416605713))) (.fork (.fork (leaf 119311441764553) (leaf 812149115899509319876720771140)) (.fork (leaf 56351433) (leaf 124801348558915))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 6 (by decide)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel)),⟨(monoC true 25 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 5218911) (.fork (leaf 54335955) (leaf 62128917192781))) (.fork (.fork (leaf 96218610196615) (leaf 476799378221)) (.fork (leaf 4522391) (leaf 55827081)))) (.fork (.fork (leaf 43488321625) (.fork (leaf 85221614641283) (leaf 440690401997))) (.fork (.fork (leaf 136905641074869) (leaf 472369652513)) (.fork (leaf 38655893521) (leaf 4538755))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 9 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩⟩⟩,⟨⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (bothC h 7 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132507191861423) (.fork (leaf 54431396159491) (leaf 127008828055651))) (.fork (.fork (leaf 55024167) (leaf 1247920940039705221737177612408)) (.fork (leaf 4571563) (leaf 140204578398331)))) (.fork (.fork (.fork (leaf 125907840344261) (leaf 117110136316053)) (.fork (leaf 452771472107) (leaf 69825498701855))) (.fork (.fork (leaf 139103053717709) (leaf 53002939)) (.fork (leaf 88521357615255) (leaf 467805692693))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 13 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 66526963769417) (.fork (leaf 26941189365777) (leaf 15935667331822084195))) (.fork (.fork (leaf 1010224360840251973481186525208) (leaf 460288582399)) (.fork (leaf 138001260044443) (leaf 4342113)))) (.fork (.fork (leaf 681) (.fork (leaf 96217938927759) (leaf 62128917192783))) (.fork (.fork (leaf 124805778268291) (leaf 475322802985)) (.fork (leaf 4522493) (leaf 4235779))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55777923) (.fork (leaf 43085619283) (leaf 53746059))) (.fork (.fork (leaf 4424141) (leaf 138005152948451)) (.fork (leaf 40133315338245) (leaf 68725987057741)))) (.fork (.fork (leaf 99513654485043) (.fork (leaf 136903761928345) (leaf 4440451))) (.fork (.fork (leaf 4473289) (leaf 102814740209691)) (.fork (leaf 56711925) (leaf 47245819920))))) :=
  ⟨⟨⟨(monoC true 17 5 (by decide)),⟨(carry (bothC h 40 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 22 7 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 133606032564323) (.fork (leaf 132505178579089) (leaf 137997098901611))) (.fork (.fork (leaf 58384695) (leaf 1158778375661147563935220793428)) (.fork (leaf 66528037642343) (leaf 100615582834823)))) (.fork (.fork (leaf 42414448713) (.fork (leaf 110512261177481) (leaf 53401953))) (.fork (.fork (leaf 130305886822477) (leaf 66528306044981)) (.fork (leaf 80823165411331) (leaf 62129856897103))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 26 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 35 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16512158879041675419) (.fork (leaf 138004481728683) (leaf 4571545))) (.fork (.fork (leaf 56498907) (leaf 140200551833775)) (.fork (leaf 124802288148579) (leaf 133)))) (.fork (.fork (.fork (leaf 54483429) (leaf 114912858316945)) (.fork (leaf 931005867666333557036501631032) (leaf 127005875364007))) (.fork (.fork (leaf 478410187567) (leaf 37933755179011)) (.fork (leaf 66526963769431) (leaf 4407751))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 10 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 31 62 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136904835899593) (.fork (leaf 55990941) (leaf 871577492225609515379708264480))) (.fork (.fork (leaf 35738221977645) (leaf 112711552966797)) (.fork (leaf 57826173) (leaf 134702322573365)))) (.fork (.fork (leaf 134702322065461) (.fork (leaf 91818415939715) (leaf 121506840682651))) (.fork (.fork (leaf 466194883345) (leaf 1193447346517305449837751713954)) (.fork (leaf 4424081) (leaf 139105066262651))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel)),⟨(monoC true 18 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 28 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 23 47 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4522489) (.fork (leaf 4456873) (leaf 58384765))) (.fork (.fork (leaf 470624609051) (leaf 97318524526737)) (.fork (leaf 89619526868995) (leaf 1129071441200555326253214793800)))) (.fork (.fork (leaf 102814874558491) (.fork (leaf 463107498759) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 4260217) (leaf 72020360470531)) (.fork (leaf 95119232573485) (leaf 138004481400955))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(incC true 26 52 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel)),⟨(incC true 21 42 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440549) (.fork (leaf 55417431) (leaf 4555189))) (.fork (.fork (leaf 41743278143) (leaf 84122371432583)) (.fork (leaf 53188935) (leaf 57252663)))) (.fork (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 4587991) (leaf 120406925860891))) (.fork (.fork (leaf 16512123694669062235) (leaf 1010224359954776731096469012504)) (.fork (leaf 56335047) (leaf 124801751228515))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),⟨(monoC true 15 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 30 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 1 (by decide)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 5014111) (.fork (leaf 54319569) (leaf 62127843418185))) (.fork (.fork (leaf 1242968575345848894931856703606) (leaf 125906229502117)) (.fork (leaf 476665144109) (leaf 96218744414351)))) (.fork (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 54628696190)) (.fork (leaf 132506789404873) (leaf 55810695))) (.fork (.fork (leaf 43354087511) (leaf 440556167885)) (.fork (leaf 4538829) (leaf 139104933028021))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 9 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,⟨(incC true 30 61 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (bothC h 42 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 472235418401) (.fork (leaf 51132995575837) (leaf 4505987))) (.fork (.fork (leaf 140203907735759) (leaf 4407707)) (.fork (leaf 114909770817673) (leaf 54893079)))) (.fork (.fork (leaf 137997233119339) (.fork (leaf 4211027) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 58384719) (leaf 4506027)) (.fork (leaf 140204578791547) (leaf 124808731320451))))) :=
  ⟨⟨⟨(incC true 27 55 9 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 38 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 116008879808643) (.fork (leaf 452637237995) (leaf 4374793))) (.fork (.fork (leaf 134702322327605) (leaf 4972590)) (.fork (leaf 4407687) (leaf 53328528793617)))) (.fork (.fork (leaf 4588015) (.fork (leaf 4538781) (leaf 467671458581))) (.fork (.fork (leaf 62129722662957) (leaf 16404006515675783203)) (.fork (leaf 460154348287) (leaf 138001528610971))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel)),⟨(incC true 14 28 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 5 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel))⟩,⟨(incC true 19 38 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4292961) (.fork (leaf 679) (leaf 96216999387271))) (.fork (.fork (leaf 54155709) (leaf 1143923699357457876775989264462)) (.fork (leaf 62127843434569) (leaf 136905775440055)))) (.fork (.fork (leaf 4571565) (.fork (leaf 4465183) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 118210990497927) (leaf 66527500738633)) (.fork (leaf 53689057392) (leaf 455858856691))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 8 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 55 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 42951385169) (leaf 1138976170883411369896697168012))) (.fork (.fork (leaf 4555249) (leaf 4407683)) (.fork (leaf 16476112489837125755) (leaf 102814740275227)))) (.fork (.fork (leaf 56695539) (.fork (leaf 127008962797667) (leaf 54712833))) (.fork (.fork (leaf 137997233135739) (leaf 1158785629216065251710269030484)) (.fork (leaf 100615985504407) (leaf 42280214599))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel)),⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 22 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 92919001391241) (.fork (leaf 53385567) (leaf 53332555735117))) (.fork (.fork (leaf 138004750229731) (leaf 4522393)) (.fork (leaf 124801482776643) (leaf 931005867666333557035696324664)))) (.fork (.fork (leaf 478275953455) (.fork (leaf 85214097530899) (leaf 119311441666247))) (.fork (.fork (leaf 132506789388489) (leaf 55974555)) (.fork (leaf 101717107974297) (leaf 43891023967))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel)),⟨(monoC true 4 2 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 31 62 10 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 95118293082253) (.fork (leaf 57809787) (leaf 39058595863))) (.fork (.fork (leaf 78624276406403) (leaf 140203773255855)) (.fork (leaf 88521223397525) (leaf 466060649233)))) (.fork (.fork (leaf 881482221023039860632889884708) (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 451026428647) (leaf 4473337)) (.fork (leaf 1049828770395719859609753681960) (leaf 58384753))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel)),⟨(monoC true 28 8 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407723) (.fork (leaf 841863304062557166928214507588) (leaf 139105067032699))) (.fork (.fork (leaf 124807791796355) (leaf 65427989127267)) (.fork (leaf 50064736314) (leaf 4588003)))) (.fork (.fork (leaf 85222151577731) (.fork (leaf 55237185) (leaf 134702859460661))) (.fork (.fork (leaf 109411541508227) (leaf 4440477)) (.fork (leaf 57072417) (leaf 66526963769429))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel)),⟨(monoC true 14 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1163730740281207899548793618518) (.fork (leaf 136904835670185) (leaf 56154801))) (.fork (.fork (leaf 45099130993) (leaf 443375084243)) (.fork (leaf 57990033) (leaf 4489645)))) (.fork (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4522453)) (.fork (leaf 66528037642341) (leaf 53286355050))) (.fork (.fork (leaf 55630449) (leaf 1084509830141125496230477217846)) (.fork (leaf 1138976170440675999679115264076) (leaf 4489713))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩,⟨⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,⟨(monoC true 29 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 97318390276241) (.fork (leaf 67626072694811) (leaf 119311307448473))) (.fork (.fork (leaf 107212249784323) (leaf 61029808201775)) (.fork (leaf 87421577420827) (leaf 127008827564131)))) (.fork (.fork (leaf 46574649350) (.fork (leaf 447939044063) (leaf 4440571))) (.fork (.fork (leaf 114912724066501) (leaf 4555237)) (.fork (leaf 625) (leaf 767577834835439091427274276902))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 2 (by decide)) (by decide +kernel)),⟨(incC true 11 22 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 92919001325703) (.fork (leaf 130306155323469) (leaf 62126769446957))) (.fork (.fork (leaf 53332287299657) (leaf 461630923525)) (.fork (leaf 445120127705) (leaf 53331750395921)))) (.fork (.fork (leaf 127005338443943) (.fork (leaf 58219437) (leaf 53332287348821))) (.fork (.fork (leaf 457335431929) (leaf 649)) (.fork (leaf 85221748859011) (leaf 139104664461493))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,⟨(incC true 9 19 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel)),⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 17 35 8 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 577) (.fork (leaf 4563499) (leaf 4522395))) (.fork (.fork (leaf 56875785) (leaf 46734412161093)) (.fork (leaf 133606435217507) (leaf 990414902064898750246649167888)))) (.fork (.fork (leaf 55040553) (.fork (leaf 137996964618331) (leaf 58384737))) (.fork (.fork (leaf 138005018534011) (leaf 97318389293101)) (.fork (leaf 125908377215173) (leaf 65427854876743))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 23 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 13 4 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 117110136348821) (.fork (leaf 4440501) (leaf 121510330736797))) (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 62125695688749)) (.fork (leaf 86322064891931) (leaf 1010224360840251973481320742936)))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 4366867)) (.fork (leaf 69823216607263) (leaf 443777786579))) (.fork (.fork (leaf 124806046703747) (leaf 58039191)) (.fork (leaf 4555261) (leaf 119311441272983))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 643) (.fork (leaf 53762445) (leaf 4440525))) (.fork (.fork (leaf 138005287166179) (leaf 57629541)) (.fork (leaf 53332555702301) (leaf 4506057)))) (.fork (.fork (leaf 140203907735783) (.fork (leaf 120406926254107) (leaf 464584073995))) (.fork (.fork (leaf 29139004465157) (leaf 47380054034)) (.fork (leaf 4374849) (leaf 125909316690019))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 6 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54843921) (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522))) (.fork (.fork (leaf 58384705) (leaf 130304812884013)) (.fork (leaf 1158785629363652716749034913876) (leaf 62129454243913)))) (.fork (.fork (leaf 118207768879239) (.fork (leaf 633) (leaf 110512261243017))) (.fork (.fork (leaf 437468783299) (leaf 112713163448397)) (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616))))) :=
  ⟨⟨⟨(monoC true 12 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 31 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 4 8 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57432909) (.fork (leaf 99517815234611) (leaf 89619258433539))) (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 62129856897071)) (.fork (leaf 16408563441617887363) (leaf 132507057823917)))) (.fork (.fork (leaf 87421711769627) (.fork (leaf 56515293) (leaf 54499815))) (.fork (.fork (leaf 931005867666333557036501762104) (leaf 7129)) (.fork (leaf 85218258296859) (leaf 136904835899561))))) :=
  ⟨⟨⟨(monoC true 26 7 (by decide)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel)),⟨(monoC true 21 6 (by decide)),(monoC true 10 4 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel)),(limitC h true)⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 871577492225609516479219892256) (.fork (leaf 33538661785629) (leaf 53975463))) (.fork (.fork (leaf 473711993635) (leaf 103916265447477)) (.fork (leaf 138003542139035) (leaf 109410601984131)))) (.fork (.fork (.fork (leaf 56924943) (leaf 49259331630)) (.fork (leaf 4456849) (leaf 140204577906811))) (.fork (.fork (leaf 841863304062557166928214392852) (leaf 4555257)) (.fork (leaf 4473257) (leaf 58384767))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩⟩,⟨⟨(incC true 28 56 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 23 9 (by decide)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4588025))) (.fork (.fork (leaf 46734412128261) (leaf 4440547)) (.fork (leaf 4489617) (leaf 101716973625397)))) (.fork (.fork (leaf 39729766433) (.fork (leaf 138003676356763) (leaf 83022725570691))) (.fork (.fork (leaf 466329117457) (leaf 85214231748627)) (.fork (leaf 16084282273381965851) (leaf 128108474212521))))) (.fork (.fork (.fork (leaf 119307817394327) (.fork (leaf 56007327) (leaf 871577492225609516479488327712))) (.fork (.fork (leaf 44562194537) (leaf 68723570810925)) (.fork (leaf 57842559) (leaf 130303738880045)))) (.fork (.fork (leaf 52615184480) (.fork (leaf 131407143526599) (leaf 55597677))) (.fork (.fork (leaf 130306960629837) (leaf 68727329300533)) (.fork (leaf 1228109365533442170262822191216) (leaf 470490374939)))))) (.fork (.fork (.fork (.fork (leaf 97318524526761) (.fork (leaf 136903762043033) (leaf 107211444477955))) (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 16404059292234702979)) (.fork (leaf 139104396091565) (leaf 86322065858587)))) (.fork (.fork (leaf 140200551768223) (.fork (leaf 54516201) (leaf 132505178595529))) (.fork (.fork (leaf 72018749857795) (leaf 95119232770093)) (.fork (leaf 138005018271867) (leaf 130303738617901))))) (.fork (.fork (.fork (leaf 125908377247941) (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676))) (.fork (.fork (leaf 52232641437727) (leaf 41206341687)) (.fork (leaf 139103053717661) (leaf 4538759)))) (.fork (.fork (leaf 434381398715) (.fork (leaf 105014166282395) (leaf 57236277))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 87421576536091)) (.fork (leaf 59930162339885) (leaf 1010224360840220446634527490072))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56318661) (.fork (leaf 103915996946589) (leaf 113811198713999))) (.fork (.fork (leaf 124806583574659) (leaf 475457037097)) (.fork (leaf 4588029) (leaf 54225993848)))) (.fork (.fork (leaf 55794309) (.fork (leaf 43433863667727) (leaf 4407735))) (.fork (.fork (leaf 53332555800657) (leaf 43219853397)) (.fork (leaf 440421933773) (leaf 4489677))))) (.fork (.fork (.fork (leaf 827006209981051255051862458382) (.fork (leaf 138005018599635) (leaf 472101184289))) (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 38118957065)) (.fork (leaf 4473219) (leaf 4538825)))) (.fork (.fork (leaf 120409073868827) (.fork (leaf 56728311) (leaf 46732801187861))) (.fork (.fork (leaf 4399639) (leaf 125909316427875)) (.fork (leaf 54860307) (leaf 95119231787051)))))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 58384713) (leaf 4440491))) (.fork (.fork (leaf 53332555800661) (leaf 139105066770555)) (.fork (leaf 4391291) (leaf 124807926014083)))) (.fork (.fork (leaf 85222285795459) (.fork (leaf 452503003883) (leaf 69825498701911))) (.fork (.fork (leaf 109412615250051) (leaf 4489629)) (.fork (leaf 467537224469) (leaf 119307817394325))))) (.fork (.fork (.fork (leaf 460020114175) (.fork (leaf 673) (leaf 54139323))) (.fork (.fork (leaf 140204444672183) (leaf 4522401)) (.fork (leaf 89618989211651) (leaf 4506029)))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 1005271996146404660473263865878)) (.fork (leaf 455724622579) (leaf 42817151055))) (.fork (.fork (leaf 88520954880137) (leaf 53598585)) (.fork (leaf 1138971334737397541162416439372) (leaf 4506097)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 470893077275) (.fork (leaf 132503030833321) (leaf 136903762026649))) (.fork (.fork (leaf 107213323526147) (leaf 102815008776219)) (.fork (leaf 4563499) (leaf 54696447)))) (.fork (.fork (leaf 132505178579145) (.fork (leaf 4489723) (leaf 1158785629363652716748094996564))) (.fork (.fork (leaf 119311307448517) (leaf 51809779796)) (.fork (leaf 56630687899719) (leaf 4588005))))) (.fork (.fork (.fork (leaf 55450203) (.fork (leaf 42334217805837) (leaf 42145980485))) (.fork (.fork (leaf 110511187370119) (leaf 435992208065)) (.fork (leaf 114912723574861) (leaf 57285435)))) (.fork (.fork (leaf 4407727) (.fork (leaf 62125695672337) (leaf 119311441764505))) (.fork (.fork (leaf 4456857) (leaf 56367819)) (.fork (leaf 124801751244899) (leaf 54352341)))))) (.fork (.fork (.fork (.fork (leaf 4587983) (.fork (leaf 100616656707719) (leaf 476933612333))) (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 15976165094388424707)) (.fork (leaf 43756789853) (leaf 94018647187587)))) (.fork (.fork (leaf 53926305) (.fork (leaf 139104664330421) (leaf 4571523))) (.fork (.fork (leaf 4538779) (leaf 48453926946)) (.fork (leaf 129207851573347) (leaf 990414902064831194602836918288))))) (.fork (.fork (.fork (leaf 450892194535) (.fork (leaf 1049843277505555235159850156072) (leaf 58384741))) (.fork (.fork (leaf 4571561) (leaf 841863304062557166928214507540)) (.fork (leaf 139105067229307) (leaf 95111044505613)))) (.fork (.fork (leaf 1153833264669805403740172337234) (.fork (leaf 49796268086) (leaf 4538769))) (.fork (.fork (leaf 55220799) (leaf 4227337)) (.fork (leaf 134702591025205) (leaf 40132468775))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138003407790235) (.fork (leaf 4407791) (leaf 1020129090227928585098253926428))) (.fork (.fork (leaf 57056031) (leaf 1163737993836125587323841855574)) (.fork (leaf 136905372803241) (leaf 136901614280873)))) (.fork (.fork (leaf 871577491081897872010833952800) (.fork (leaf 44964896879) (leaf 35738356211743))) (.fork (.fork (leaf 44535523156041) (leaf 4424097)) (.fork (leaf 4424109) (leaf 4440533))))) (.fork (.fork (.fork (leaf 135805190037703) (.fork (leaf 55614063) (leaf 42682916941))) (.fork (.fork (leaf 53565813) (leaf 1138976170883397857448144502860)) (.fork (leaf 4424177) (leaf 88521357598865)))) (.fork (.fork (leaf 57465681) (.fork (leaf 132503030849709) (leaf 67626206978075))) (.fork (.fork (leaf 107211712913411) (leaf 703197093815532109814848192524)) (.fork (leaf 1129066605497276867736515969096) (leaf 69826438291535)))))) (.fork (.fork (.fork (.fork (leaf 16480603444543774819) (.fork (leaf 130307497500845) (leaf 120407060602907))) (.fork (.fork (leaf 56548065) (leaf 1104319288916514748262704726078)) (.fork (leaf 54663675) (leaf 4276601)))) (.fork (.fork (leaf 72022507954179) (.fork (leaf 130303739125805) (leaf 1252872095844639916863203786938))) (.fork (.fork (leaf 4243837) (leaf 51407077454)) (.fork (leaf 4473317) (leaf 623))))) (.fork (.fork (.fork (leaf 92918464454791) (.fork (leaf 53205321) (leaf 53330676293661))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 1010214688548219814063071363096)) (.fork (leaf 461496689413) (leaf 42686259806)))) (.fork (.fork (.fork (leaf 444985893593) (leaf 100617059377319)) (.fork (leaf 58203051) (leaf 131403384971431))) (.fork (.fork (leaf 132506789404841) (leaf 457201197817)) (.fork (leaf 4522423) (leaf 647))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55528894341157) (.fork (leaf 4587981) (leaf 136905641205941))) (.fork (.fork (leaf 106113677861009) (leaf 57662313)) (.fork (leaf 4530727) (leaf 140203907735727)))) (.fork (.fork (leaf 4440475) (.fork (leaf 464852542219) (leaf 99515801968661))) (.fork (.fork (leaf 48051224604) (leaf 127008828317795)) (.fork (leaf 990414902064898750246514917392) (leaf 137997233119323))))) (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1049843277800734667185862017064) (leaf 58384725))) (.fork (.fork (leaf 140204578660475) (leaf 4522451)) (.fork (leaf 117111747322053) (leaf 61029808365639)))) (.fork (.fork (leaf 50601672770) (.fork (leaf 99516339658901) (leaf 1079557465668652625655670014100))) (.fork (.fork (leaf 53332689936415) (leaf 4972718)) (.fork (leaf 53008689) (leaf 53330676293663)))))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184164016208) (.fork (leaf 4571549) (leaf 57105189))) (.fork (.fork (leaf 35737416622125) (leaf 4407767)) (.fork (leaf 68727060930605) (leaf 15940171481205268579)))) (.fork (.fork (leaf 56187573) (.fork (leaf 138001260109979) (leaf 45636067449))) (.fork (.fork (leaf 113809185431687) (leaf 443643552467)) (.fork (leaf 1143928535577249675705230868558) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 58022805) (.fork (leaf 4489725) (leaf 127007083520135))) (.fork (.fork (leaf 53823291506) (leaf 641)) (.fork (leaf 69827109511271) (leaf 4588017)))) (.fork (.fork (leaf 88521223381137) (.fork (leaf 132503030833297) (leaf 4432411))) (.fork (.fork (leaf 4456905) (leaf 120406926319643)) (.fork (leaf 464449839883) (leaf 129207986053219))))))) (.fork (.fork (.fork (.fork (.fork (leaf 448207512287) (.fork (leaf 137997098901619) (leaf 130303739076653))) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 52212482138)) (.fork (leaf 631) (leaf 110511187435657)))) (.fork (.fork (leaf 437334549187) (.fork (leaf 121509793800269) (leaf 68727597867061))) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 76425118900227)) (.fork (leaf 69826572574823) (leaf 16516663028424859803))))) (.fork (.fork (.fork (leaf 4260169) (.fork (leaf 4538777) (leaf 105015642808479))) (.fork (.fork (leaf 124801482776611) (leaf 58399683)) (.fork (leaf 11545476112387) (leaf 53332287348809)))) (.fork (.fork (leaf 140204578824383) (.fork (leaf 132506789388457) (leaf 136901614297269))) (.fork (.fork (leaf 655) (leaf 112711552868493)) (.fork (leaf 53959077) (leaf 1030033819615609698666218127392)))))) (.fork (.fork (.fork (.fork (leaf 99517816021045) (.fork (leaf 583) (leaf 1223161534422098876556561989742))) (.fork (.fork (leaf 88521223397517) (leaf 56908557)) (.fork (leaf 48856629288) (leaf 133605897822307)))) (.fork (.fork (leaf 55073325) (.fork (leaf 935920755438411884356153589818) (leaf 4497955))) (.fork (.fork (leaf 4424105) (leaf 58384761)) (.fork (leaf 4555177) (leaf 140204713140347))))) (.fork (.fork (.fork (leaf 4506001) (.fork (leaf 101716973494325) (leaf 593))) (.fork (.fork (leaf 138003407855771) (leaf 91818818592899)) (.fork (leaf 1223161534459014884902752075886) (leaf 4432411)))) (.fork (.fork (.fork (leaf 85214231748619) (leaf 16079778123998781467)) (.fork (leaf 136905372803273) (leaf 101716973658265))) (.fork (.fork (leaf 871577492225609516479488393248) (leaf 665)) (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424149) (.fork (leaf 66527500755017) (leaf 52883652708))) (.fork (.fork (leaf 455456154355) (leaf 437603017411)) (.fork (leaf 68727329169461) (leaf 1228113899115955198964373258352)))) (.fork (.fork (leaf 57449295) (.fork (leaf 80823433846787) (leaf 1129071441495703231432567619656))) (.fork (.fork (leaf 132507057627309) (leaf 86322065793051)) (.fork (leaf 56531679) (leaf 54532587))))) (.fork (.fork (.fork (leaf 1044890913106887354177939357734) (.fork (leaf 72019286728707) (leaf 103915460059181))) (.fork (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068)) (.fork (leaf 55401045) (leaf 4522421)))) (.fork (.fork (leaf 69825364418591) (.fork (leaf 615) (leaf 139103053652125))) (.fork (.fork (leaf 114912724033613) (leaf 122606352326811)) (.fork (leaf 1064700371365736244199323451438) (leaf 68726792233005)))))) (.fork (.fork (.fork (.fork (leaf 16516627844052246619) (.fork (leaf 139100905971885) (leaf 124801482793059))) (.fork (.fork (leaf 5014110) (leaf 54303183)) (.fork (leaf 4407759) (leaf 53331750395977)))) (.fork (.fork (leaf 99517413531813) (.fork (leaf 58186665) (leaf 54494462076))) (.fork (.fork (leaf 457066963705) (leaf 645)) (.fork (leaf 53778831) (leaf 4506061))))) (.fork (.fork (.fork (leaf 66528440279095) (.fork (leaf 827006209981051255601953816590) (leaf 138005018599603))) (.fork (.fork (leaf 57645927) (leaf 4407731)) (.fork (leaf 68725718556749) (leaf 569)))) (.fork (.fork (.fork (leaf 52229017165851) (leaf 4587977)) (.fork (leaf 132507192058031) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 464718308107) (leaf 46732801122309)) (.fork (leaf 54876693) (leaf 137997233119347))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48934106603603) (.fork (leaf 140204578857083) (leaf 124808194449539))) (.fork (.fork (leaf 98416693764227) (leaf 55253571)) (.fork (leaf 53332690001951) (leaf 40669405231)))) (.fork (.fork (leaf 965653078595662189055595044870) (.fork (leaf 52822711) (leaf 35736342749201))) (.fork (.fork (leaf 4522397) (leaf 57088803)) (.fork (leaf 66526426865737) (leaf 16408510665058967587))))) (.fork (.fork (.fork (leaf 56171187) (.fork (leaf 138001394393243) (leaf 45501833335))) (.fork (.fork (leaf 69823350956063) (leaf 443509318355)) (.fork (leaf 1143928535060736335292688089166) (leaf 53331750412361)))) (.fork (.fork (leaf 58006419) (.fork (leaf 107211175518211) (leaf 4555181))) (.fork (.fork (leaf 4440573) (leaf 4587989)) (.fork (leaf 69827243532351) (leaf 1084509830362490931464203714614)))))) (.fork (.fork (.fork (.fork (leaf 639) (.fork (leaf 1138976170883411369896697167948) (leaf 4530727))) (.fork (.fork (leaf 53332555767885) (leaf 955748349207967563039883952259)) (.fork (leaf 136904835801289) (leaf 16480616639220310139)))) (.fork (.fork (leaf 120407194820635) (.fork (leaf 45631544647683) (leaf 4407743))) (.fork (.fork (leaf 46843117578) (leaf 448073278175)) (.fork (leaf 114912724066449) (leaf 4391289))))) (.fork (.fork (.fork (leaf 4407719) (.fork (leaf 130304007577645) (leaf 4522491))) (.fork (.fork (leaf 1158785629363639204299945443412) (leaf 4358525)) (.fork (leaf 51944013910) (leaf 87421443301511)))) (.fork (.fork (.fork (leaf 629) (leaf 110512261111943)) (.fork (leaf 53330676293649) (leaf 4456879))) (.fork (.fork (leaf 138004616012003) (leaf 4473241)) (.fork (leaf 461765157637) (leaf 124802288115811)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 445254361817) (.fork (leaf 931005867666333555936184696888) (leaf 62128917192777))) (.fork (.fork (leaf 4407799) (leaf 58383297)) (.fork (leaf 66526426882133) (leaf 85214231765019)))) (.fork (.fork (leaf 15971660945005240323) (.fork (leaf 136905372803301) (leaf 55958169))) (.fork (.fork (leaf 101717107974313) (leaf 653)) (.fork (leaf 53942691) (leaf 134705544077493))))) (.fork (.fork (.fork (leaf 653673446877058986333161201670) (.fork (leaf 99513654485013) (leaf 4596271))) (.fork (.fork (leaf 52231030431771) (leaf 4571547)) (.fork (leaf 56892171) (leaf 42336097181701)))) (.fork (.fork (leaf 129207851311203) (.fork (leaf 55056939) (leaf 137996964552795))) (.fork (.fork (leaf 4456953) (leaf 1049843277800734667185996464168)) (.fork (leaf 1054795642494563965795006758954) (leaf 841863303177095435342177665044)))))) (.fork (.fork (.fork (.fork (leaf 139105067163771) (.fork (leaf 95115071070253) (leaf 4596271))) (.fork (.fork (leaf 4571537) (leaf 452368769771)) (.fork (leaf 103915996749877) (leaf 599)))) (.fork (.fork (leaf 91819355463811) (.fork (leaf 112707257376845) (leaf 4424093))) (.fork (.fork (leaf 53332287332425) (leaf 85218258313243)) (.fork (leaf 132506789159081) (leaf 56138415))))) (.fork (.fork (.fork (leaf 136901614280857) (.fork (leaf 871577492225609516479488393296) (leaf 671))) (.fork (.fork (leaf 69823350956087) (leaf 54122937)) (.fork (leaf 53331750412365) (leaf 473980461859)))) (.fork (.fork (leaf 4440493) (.fork (leaf 4473301) (leaf 455590388467))) (.fork (.fork (leaf 5218380) (leaf 53582199)) (.fork (leaf 1138976170883411369896696709196) (leaf 4456945))))))) (.fork (.fork (.fork (.fork (.fork (leaf 470758843163) (.fork (leaf 89620063739907) (leaf 1129071441495734758279361364040))) (.fork (.fork (leaf 69826438291503) (leaf 16476099295160590435)) (.fork (leaf 44535523156043) (leaf 139104127393965)))) (.fork (.fork (leaf 87421577486363) (.fork (leaf 463241732871) (leaf 125909315919971))) (.fork (.fork (leaf 54680061) (leaf 4301323)) (.fork (leaf 58384669) (leaf 4407803))))) (.fork (.fork (.fork (leaf 4268551) (.fork (leaf 56630151028807) (leaf 4506085))) (.fork (.fork (leaf 55433817) (leaf 41877512257)) (.fork (leaf 110510650499207) (leaf 435857973953)))) (.fork (.fork (leaf 121510062301261) (.fork (leaf 57269049) (leaf 35737416605713))) (.fork (.fork (leaf 119311441764553) (leaf 812149115899509319876720771140)) (.fork (leaf 56351433) (leaf 124801348558915)))))) (.fork (.fork (.fork (.fork (leaf 5218911) (.fork (leaf 54335955) (leaf 62128917192781))) (.fork (.fork (leaf 96218610196615) (leaf 476799378221)) (.fork (leaf 4522391) (leaf 55827081)))) (.fork (.fork (leaf 43488321625) (.fork (leaf 85221614641283) (leaf 440690401997))) (.fork (.fork (leaf 136905641074869) (leaf 472369652513)) (.fork (leaf 38655893521) (leaf 4538755))))) (.fork (.fork (.fork (leaf 132507191861423) (.fork (leaf 54431396159491) (leaf 127008828055651))) (.fork (.fork (leaf 55024167) (leaf 1247920940039705221737177612408)) (.fork (leaf 4571563) (leaf 140204578398331)))) (.fork (.fork (.fork (leaf 125907840344261) (leaf 117110136316053)) (.fork (leaf 452771472107) (leaf 69825498701855))) (.fork (.fork (leaf 139103053717709) (leaf 53002939)) (.fork (leaf 88521357615255) (leaf 467805692693)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526963769417) (.fork (leaf 26941189365777) (leaf 15935667331822084195))) (.fork (.fork (leaf 1010224360840251973481186525208) (leaf 460288582399)) (.fork (leaf 138001260044443) (leaf 4342113)))) (.fork (.fork (leaf 681) (.fork (leaf 96217938927759) (leaf 62128917192783))) (.fork (.fork (leaf 124805778268291) (leaf 475322802985)) (.fork (leaf 4522493) (leaf 4235779))))) (.fork (.fork (.fork (leaf 55777923) (.fork (leaf 43085619283) (leaf 53746059))) (.fork (.fork (leaf 4424141) (leaf 138005152948451)) (.fork (leaf 40133315338245) (leaf 68725987057741)))) (.fork (.fork (leaf 99513654485043) (.fork (leaf 136903761928345) (leaf 4440451))) (.fork (.fork (leaf 4473289) (leaf 102814740209691)) (.fork (leaf 56711925) (leaf 47245819920)))))) (.fork (.fork (.fork (.fork (leaf 133606032564323) (.fork (leaf 132505178579089) (leaf 137997098901611))) (.fork (.fork (leaf 58384695) (leaf 1158778375661147563935220793428)) (.fork (leaf 66528037642343) (leaf 100615582834823)))) (.fork (.fork (leaf 42414448713) (.fork (leaf 110512261177481) (leaf 53401953))) (.fork (.fork (leaf 130305886822477) (leaf 66528306044981)) (.fork (leaf 80823165411331) (leaf 62129856897103))))) (.fork (.fork (.fork (leaf 16512158879041675419) (.fork (leaf 138004481728683) (leaf 4571545))) (.fork (.fork (leaf 56498907) (leaf 140200551833775)) (.fork (leaf 124802288148579) (leaf 133)))) (.fork (.fork (.fork (leaf 54483429) (leaf 114912858316945)) (.fork (leaf 931005867666333557036501631032) (leaf 127005875364007))) (.fork (.fork (leaf 478410187567) (leaf 37933755179011)) (.fork (leaf 66526963769431) (leaf 4407751))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904835899593) (.fork (leaf 55990941) (leaf 871577492225609515379708264480))) (.fork (.fork (leaf 35738221977645) (leaf 112711552966797)) (.fork (leaf 57826173) (leaf 134702322573365)))) (.fork (.fork (leaf 134702322065461) (.fork (leaf 91818415939715) (leaf 121506840682651))) (.fork (.fork (leaf 466194883345) (leaf 1193447346517305449837751713954)) (.fork (leaf 4424081) (leaf 139105066262651))))) (.fork (.fork (.fork (leaf 4522489) (.fork (leaf 4456873) (leaf 58384765))) (.fork (.fork (leaf 470624609051) (leaf 97318524526737)) (.fork (leaf 89619526868995) (leaf 1129071441200555326253214793800)))) (.fork (.fork (leaf 102814874558491) (.fork (leaf 463107498759) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 4260217) (leaf 72020360470531)) (.fork (leaf 95119232573485) (leaf 138004481400955)))))) (.fork (.fork (.fork (.fork (leaf 4440549) (.fork (leaf 55417431) (leaf 4555189))) (.fork (.fork (leaf 41743278143) (leaf 84122371432583)) (.fork (leaf 53188935) (leaf 57252663)))) (.fork (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 4587991) (leaf 120406925860891))) (.fork (.fork (leaf 16512123694669062235) (leaf 1010224359954776731096469012504)) (.fork (leaf 56335047) (leaf 124801751228515))))) (.fork (.fork (.fork (leaf 5014111) (.fork (leaf 54319569) (leaf 62127843418185))) (.fork (.fork (leaf 1242968575345848894931856703606) (leaf 125906229502117)) (.fork (leaf 476665144109) (leaf 96218744414351)))) (.fork (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 54628696190)) (.fork (leaf 132506789404873) (leaf 55810695))) (.fork (.fork (leaf 43354087511) (leaf 440556167885)) (.fork (leaf 4538829) (leaf 139104933028021))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 472235418401) (.fork (leaf 51132995575837) (leaf 4505987))) (.fork (.fork (leaf 140203907735759) (leaf 4407707)) (.fork (leaf 114909770817673) (leaf 54893079)))) (.fork (.fork (leaf 137997233119339) (.fork (leaf 4211027) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 58384719) (leaf 4506027)) (.fork (leaf 140204578791547) (leaf 124808731320451))))) (.fork (.fork (.fork (leaf 116008879808643) (.fork (leaf 452637237995) (leaf 4374793))) (.fork (.fork (leaf 134702322327605) (leaf 4972590)) (.fork (leaf 4407687) (leaf 53328528793617)))) (.fork (.fork (leaf 4588015) (.fork (leaf 4538781) (leaf 467671458581))) (.fork (.fork (leaf 62129722662957) (leaf 16404006515675783203)) (.fork (leaf 460154348287) (leaf 138001528610971)))))) (.fork (.fork (.fork (.fork (leaf 4292961) (.fork (leaf 679) (leaf 96216999387271))) (.fork (.fork (leaf 54155709) (leaf 1143923699357457876775989264462)) (.fork (leaf 62127843434569) (leaf 136905775440055)))) (.fork (.fork (leaf 4571565) (.fork (leaf 4465183) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 118210990497927) (leaf 66527500738633)) (.fork (leaf 53689057392) (leaf 455858856691))))) (.fork (.fork (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 42951385169) (leaf 1138976170883411369896697168012))) (.fork (.fork (leaf 4555249) (leaf 4407683)) (.fork (leaf 16476112489837125755) (leaf 102814740275227)))) (.fork (.fork (leaf 56695539) (.fork (leaf 127008962797667) (leaf 54712833))) (.fork (.fork (leaf 137997233135739) (leaf 1158785629216065251710269030484)) (.fork (leaf 100615985504407) (leaf 42280214599))))))) (.fork (.fork (.fork (.fork (.fork (leaf 92919001391241) (.fork (leaf 53385567) (leaf 53332555735117))) (.fork (.fork (leaf 138004750229731) (leaf 4522393)) (.fork (leaf 124801482776643) (leaf 931005867666333557035696324664)))) (.fork (.fork (leaf 478275953455) (.fork (leaf 85214097530899) (leaf 119311441666247))) (.fork (.fork (leaf 132506789388489) (leaf 55974555)) (.fork (leaf 101717107974297) (leaf 43891023967))))) (.fork (.fork (.fork (leaf 95118293082253) (.fork (leaf 57809787) (leaf 39058595863))) (.fork (.fork (leaf 78624276406403) (leaf 140203773255855)) (.fork (leaf 88521223397525) (leaf 466060649233)))) (.fork (.fork (leaf 881482221023039860632889884708) (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 451026428647) (leaf 4473337)) (.fork (leaf 1049828770395719859609753681960) (leaf 58384753)))))) (.fork (.fork (.fork (.fork (leaf 4407723) (.fork (leaf 841863304062557166928214507588) (leaf 139105067032699))) (.fork (.fork (leaf 124807791796355) (leaf 65427989127267)) (.fork (leaf 50064736314) (leaf 4588003)))) (.fork (.fork (leaf 85222151577731) (.fork (leaf 55237185) (leaf 134702859460661))) (.fork (.fork (leaf 109411541508227) (leaf 4440477)) (.fork (leaf 57072417) (leaf 66526963769429))))) (.fork (.fork (.fork (leaf 1163730740281207899548793618518) (.fork (leaf 136904835670185) (leaf 56154801))) (.fork (.fork (leaf 45099130993) (leaf 443375084243)) (.fork (leaf 57990033) (leaf 4489645)))) (.fork (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4522453)) (.fork (leaf 66528037642341) (leaf 53286355050))) (.fork (.fork (leaf 55630449) (leaf 1084509830141125496230477217846)) (.fork (leaf 1138976170440675999679115264076) (leaf 4489713)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 97318390276241) (.fork (leaf 67626072694811) (leaf 119311307448473))) (.fork (.fork (leaf 107212249784323) (leaf 61029808201775)) (.fork (leaf 87421577420827) (leaf 127008827564131)))) (.fork (.fork (leaf 46574649350) (.fork (leaf 447939044063) (leaf 4440571))) (.fork (.fork (leaf 114912724066501) (leaf 4555237)) (.fork (leaf 625) (leaf 767577834835439091427274276902))))) (.fork (.fork (.fork (leaf 92919001325703) (.fork (leaf 130306155323469) (leaf 62126769446957))) (.fork (.fork (leaf 53332287299657) (leaf 461630923525)) (.fork (leaf 445120127705) (leaf 53331750395921)))) (.fork (.fork (leaf 127005338443943) (.fork (leaf 58219437) (leaf 53332287348821))) (.fork (.fork (leaf 457335431929) (leaf 649)) (.fork (leaf 85221748859011) (leaf 139104664461493)))))) (.fork (.fork (.fork (.fork (leaf 577) (.fork (leaf 4563499) (leaf 4522395))) (.fork (.fork (leaf 56875785) (leaf 46734412161093)) (.fork (leaf 133606435217507) (leaf 990414902064898750246649167888)))) (.fork (.fork (leaf 55040553) (.fork (leaf 137996964618331) (leaf 58384737))) (.fork (.fork (leaf 138005018534011) (leaf 97318389293101)) (.fork (leaf 125908377215173) (leaf 65427854876743))))) (.fork (.fork (.fork (leaf 117110136348821) (.fork (leaf 4440501) (leaf 121510330736797))) (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 62125695688749)) (.fork (leaf 86322064891931) (leaf 1010224360840251973481320742936)))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 4366867)) (.fork (leaf 69823216607263) (leaf 443777786579))) (.fork (.fork (leaf 124806046703747) (leaf 58039191)) (.fork (leaf 4555261) (leaf 119311441272983))))))) (.fork (.fork (.fork (.fork (.fork (leaf 643) (.fork (leaf 53762445) (leaf 4440525))) (.fork (.fork (leaf 138005287166179) (leaf 57629541)) (.fork (leaf 53332555702301) (leaf 4506057)))) (.fork (.fork (leaf 140203907735783) (.fork (leaf 120406926254107) (leaf 464584073995))) (.fork (.fork (leaf 29139004465157) (leaf 47380054034)) (.fork (leaf 4374849) (leaf 125909316690019))))) (.fork (.fork (.fork (leaf 54843921) (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522))) (.fork (.fork (leaf 58384705) (leaf 130304812884013)) (.fork (leaf 1158785629363652716749034913876) (leaf 62129454243913)))) (.fork (.fork (leaf 118207768879239) (.fork (leaf 633) (leaf 110512261243017))) (.fork (.fork (leaf 437468783299) (leaf 112713163448397)) (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616)))))) (.fork (.fork (.fork (.fork (leaf 57432909) (.fork (leaf 99517815234611) (leaf 89619258433539))) (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 62129856897071)) (.fork (leaf 16408563441617887363) (leaf 132507057823917)))) (.fork (.fork (leaf 87421711769627) (.fork (leaf 56515293) (leaf 54499815))) (.fork (.fork (leaf 931005867666333557036501762104) (leaf 7129)) (.fork (leaf 85218258296859) (leaf 136904835899561))))) (.fork (.fork (.fork (leaf 871577492225609516479219892256) (.fork (leaf 33538661785629) (leaf 53975463))) (.fork (.fork (leaf 473711993635) (leaf 103916265447477)) (.fork (leaf 138003542139035) (leaf 109410601984131)))) (.fork (.fork (.fork (leaf 56924943) (leaf 49259331630)) (.fork (leaf 4456849) (leaf 140204577906811))) (.fork (.fork (leaf 841863304062557166928214392852) (leaf 4555257)) (.fork (leaf 4473257) (leaf 58384767)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [118368613908542942973958,984185451737702101558333458,120139825651574157971476,984185451792022408108281878,120139825651606370488344,105665760641232717844510,4376341768697282874661108975269075587159,64095750325580225478420028559456,3961659608259595000986059673698,14383355602767971,127596536630518583402,116292382422731106390123,8451416384296620163979120750,8448998237527640862274719856,38133178422389894449331625460338804,8451416384296690532723298422,559878120757257931113495510918467734,4376345500660649946568466981563312214172,147384471719,109803245736,8212023098997335974059544753,8151540208379026496398659762,3822993396831870252159535780019,36775956660,38923702453,40534511798,43219194039,44830003384,49125494969,51273240762,51810177211,52884050108,53420986557,53957923006,55568732351,56105668800,56642605249,57179541698,57716478147,58253414596,59327287493,59864223942,62548906183,64159715528,64696651977,66307461322,66844397771,170744811724,7933077041195102842633949389,1901354979535,1907260625104,127989809984170758354,70363060031578063471875343061212,15624128417435869,15575371702440158,1038482444534174224814305,8451416384314775299976958205,303476245283290184458277122,7824191961460051536177631492,14334971185565964,2414432684983263628590879497600139828944789905183000,1761687081241,6992121105294975251100876247323,122688147741,146312696094,170726461727,305741993610885359085577106872766697760,150605435169,145238757668,124298760485,146312433958,86238722273439383881367815941645631050595296612655,147384996144,7824196683826534405822845235,281811264703101614960239757234191733045,281811021314179117142555161706762604854,133426352439,37971087502987729356439623719227709,114098213182,88065688506734300762017215771376346345883749060934,121467850038112489799,20182276856037083652314188550746770070456899704679666001,4375833734901530607620329944518863458643,118260847290719539541,103009051139467647226198,121467608145554379100,117432083801528930666,281815159004974887521045105129060307308,2003742097826675095729134933089820612137325,252573684006177816238196290913606439278,300707184746433506198922790395136668961347834238,8153984033592630577723019649,8560440773122258826367439238,106551312390378294972807,281815158975264327168581929053797486984,265865153430275555696232120871325012364,148461097357,146850484622,91719977986751634469926901208583196203020626432405,150606221719,1840079802776,959924146214113622600290714,535943926570914310802371699988861339,539513630661157004796986416215200157,543083334751399698791601132441538975,544868186796521045788908490554708384,328339924373105307060460657119346495905,89162127092199144606650601701643293897115918668196,15324652449206696,1797660381611,1803565961644,133426549166,15320253865824687,37808897559263344393583656522289587,20182292932555094292246288791279929949570115919937638838,1031704150026294503215545,69236481321630906087779769586108,145237709245,1798198038975,547203061275896807994572297112228306,1798735696339,311057201673539447808240220712296157653,150605697494,148997968351,126769088193474859489,122729011869162672610,567164715057864448183450861143331300,133427401189,1846523040230,1852427899368,121503641340619854313,1834710438383,306806014093868873628156406454549713856738529778,66797251107861335191704340107770,15478992077165053,1031989172572844335403519]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 12786140457530938568566654930390024063354030975339306268255444955732940840067516630344033350306779330860613765860123085863347270038214664937173465410371336594155590077502611264800237775005916866183023023790739912149706816532528406799554442988242622569321968559840700424943759378143546841551625180147357668390601535549204539789251120392089868889055899030208045674034489047048630704433497398450995950589958242719049467216125016895867192293432784401205169039906604068634104646959010363820912177035157564548751306677970191770911760176541341500737658618981492982883109446202831225712987598023768351956490520923826708193350149180412661386789272084586494301798645395799776234649968360583722776597041957106718310145525918453710285278071885603451043823505237984657394622411794625310795264161843780756005792559005434242965314212993042386822705466408307719174264839635244036473352510930843090276671879740878563172798529147989237837006195722506390810572702853328792360698056876094828904096920867815896821499756496199934569137845540208107185801863231133094537765964334221355683977583121271046686423086832860326510860865298007541676868969637127304073511707941154761724686617769870226534543375541016611450078644123277935249353383957720385028796772440527832509810310748881050784081077252675600589794828347486105860953435994296186336189111308089203273091495329605671151446453947525949602909110170393314223490435376272777689287507992198695039182612975531997336879336213146673492957933793638935588642497509161142098806695838499691979216406800436780894434488853653902964318878042437088426989880599240987015618522309692273944791465535824407573753575448070403456064977905982432008148982892082951572644493277601933173746269536625684489694109286898004311453685865355779232480554706099416087557444884768843832003071151302846667366515331600387973983517249112494340476599261360458387333403652587785153815598872966101862200568772787459181968527440739744975586580099636570108395747401402555252146949416240495803887954233408147129125701226063282971595978208166390746603239869379513647032130751261429330924125898803617049642363415529488326420389711778008958102331615748345001449797724802360358384166668641867851688422419102121908222609595658688936667534834335810301687638002094459527997861011267982031796990239645122663952338490741016523790309469880273404316254860013171389702788153870345037139168133347674688887230821122998407044756842129048774498662676345020225325160785852009205913781439696323160821414436390204714572328756715428652885357476916747624240948131957461662624089767146043020584119398958313669883449405282356520839211985107404338455608185328091625300873846553608568169994157626061831807835506555812880090375756430836596552034407983536566222781362909474155450067575019862936413071054578112920483341011667745361675895230087637010794019914464321250597306764482668352318433606104201773905577064666013555533512763148415138339867993377039299072848773376557677370787112339996309056037330014173894848280495685011885551021333004974508891444108700542184792177580758678126639997140480467192203462063340495377060260707104980462303599434248017215273710749652707080828182895344506365642718920684115413564016483823273501684603575732554551752895408002291046419125771775183354859282076376336492733913579669054717927238938790570)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [15223485031092739,14634074856264196,1786386158086,14682447462109704,145239020041,281811021314183953288591506789509632522,337644682622688423273093138116352283149,121467801659600867854,15421421283807760,148459786774,123125328636371276317,15131114779873822,126764729727234609697,4721985020816235739213540194724495856171,70581075010332554258768285504048,567179788214572678761046820105851452,147386044989,3693336544184603199,4615343940339763719919879950916,148995609160,122688934473,15025548778312268,148458738257,147386438226,1393964740100260887103775631151765384991320,311059716959742275538589418610991174236,14928779943711325,122296565148254540382,127161046494980149880,1051739115552189626389113,8536051226968805609590755965,8398524109233535368553403006,8345329897430965788102201983,4406449951068604389518596624546099466880,126372767029025149569,8371927150906203168004215426,4435693453753703026362570554606297911939,4479558951170266225448576537063611011717,305740289611161949215212099532488086151,128386126751916298906,8451413137669663191098036893,125911339679,45110495644783211040979675639321248,90989004122520579011121121537226811674958311461538,1041729071504341245629095,121503834854666343081,126764681347112178346,123918058929422537388,4971874301383395579727426818733,8451413137669733559842214575,2003697565037913247747891979933003128672949,127161042247548441270,3367337155829698736964179202743,68800059097207241285037682954937,90989004122520579011160741663113041916900956967610,88066000728069408861265608118170708138271052141251,69235813985132034476676201386695,20402606795,8533844405090736984523903692,1870148244173,15122317612913358,69907439983678096490954147074770,70581075010332608579074835452630,225985960004830868458990729612585734871,20589403074207529472151292857833917951619998830137348824,15623750214062811,271179793743935201531046476141237637859,145237971685,35536663516926800410117125085893350,120674974606304744168,69235813991036703948119510979309,4736615763168766612058005986942802563824,14730843690865394,135576195829,69235815202176403069772645077751,69235818830280045900932190638842,549169008486529847832570688017601285,14590089022247686,303082401606292808860307489078749958920,15623756119839497,4179563652427549416711757435658,82949852973047826185738552011429001487106198213388,76006292801014731719675900597689718104484476097295,76006292801014731719675900597247140372899712733969,46710264594,281811021314183953288591506791925551891,285804709538530755002259443106014761755,148457952028,300614889263531903454988079865652624839596413734,14827588903342887,1045270882404120682926890,127596536656289436460,4377674729290289191532623603213304697652,36696158793412051756081438883673414190601014,300704310045651759818437364101932021663586685753,1822360900410,1038482426519775446143805,2504646386298111504377845128535401736278849,69927249525980883532012458185539,36997412994932236559293698757727046,1798197318471,1785849221960,1051739561584473791107913,576495316749756603471949587488772956,14179337922351966,64578777929998067599363836842868,94535470996944893688172662026522354586398214559959504111215709244625795,305741993452410899726924217510437196698,37484250259842012524943799266415517,1845984662431,1038482372476579113145248,1845986104225,1857798706082,2579132422782734257734509534039403179890805988987821,117432079554097222574,1031663868564554741027759,271180036934751020713509114522490377137,305742804907268296669350351100885472179,1031694024579704590013366,188762951406608727174109169737261257655,133425566648,36707436011432756142875011244777478044095417,2308641085631612934034811810755975228691389,36843219267795362675362925625846748806222797,4391787066999378865508989894490392204242,91502756718602864931140991584341632781963547695409047832997634246808541,30506011840789485154589468643824608,64987088914085874998857036829665,3070233959825051595828614075362,8451637450077511537241461734,14836409692427239,67237149145333539506497916461064902861678645089258,69927251863552292394157164565484,67237149145334869059041965596307346540899144569838,311059554541992192645243296406311113715,1376563237625706307348182473188876302925586174191356818144203775]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 51062014231697518070397642723521723461113637888535090677676570904446326655116445245561592960343579095363018630879263656318887281716693104054531914494787013989520703073300563949510899663776521289363189982243832838540984210244135558879247468977738539989935270622747623350835001444840349742707026207396635339435944552584695672610201289863724204090132378849946062186017810912683673122090428182976912741737684591716832279676297825629956755924918881053488244659280673737012290900229475991943045898824503453594363367711776707311796387679596790521420554753206699419418217790921598098720683356204799003358276659626317231990696960524193812074867867109874293842745161559209631894822511765335926834529053003272408959463430814349718356890365041233026082806242648545863152439154341370324457241482763437248829025689798470037932551789072004936445615361082535436882662720032800211556011432653630229246747335473971333668811454083143270393476957105731917910442188154842100166734670491595232714198209991458611770716062991640940412581827187186839679228287047548136801213023348964026692074091494584477551940808211244902679391313411189803051121128852781409664976103308206538975256562324961148978416847472796836329663055139705177357884160266044883404894145408176351540949018722162953496273746873257539728946376539101171426004973227309727155520741257379271149362372190578965397012802423473275727565101808288200752242327926550587447515271834245425799973715923059906522758884516385918557258874476296565698535912917778454745048913889159240829372950114254263453864672476308976155730728351330931737881068651168759407360552639022648248621245746838853840211599882080548894485097856229490329507636818966100133080391563638022383038377000062397677410265895012312808783114840096073634624393763436462111384282580104147423585575867641342491524103564278582319204708944333424731326004788400742585871423481199513260023168934062221210971613609594615451767355893960689999688314288346104309740219179313440021697241740099933878274742671666120611645375111424125160248631154678684812926145688376669542683304021786098667447429946825184758217944029042296590607553087832006671306392200080981104136766391368216907323757088854962677614164047049476923511160186335972904148745096964058585124007754360362812257696483361926124598792676845138951325976251726070010692290612370094640956842680800750071650981620189841463663409229909852886534604124398015173377676085800095083285812207279514593541525625300667041659476092465801753543934185829260377317751107799338421025050635593615077635288103024830083045108268938812382972496107929470211485838500957871608645016907436303233370771725594987885543504623358417753128545918536087863015135940233280775900754589376961636139137899518851926554047473414414456505084931553415487059430140294299213293931752651518473551688062572920631329390225680850110437668047780420140994060828092454605550004289538725154482243299109341586291009484380264953152301782875248409870211396143065904283375597154604381997636448217509096900769547177606731029235124139227649652504027709890108286848856845565382499977689213106099724692816868528573969875182142736141545058218313725654207597048175738639576111769724153926191571853426791930721313009678903983005024222175190048790074959603544291792005290886548361917880782625483304506278519590856808485292424456318001639731050893573573385829326834117913950247155121466174247574459008913903249)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2504638410930206115896554092240310257161371,38182532481019269939473286272107504597714140801106491430913714539208730911098240442417538016388430581174221510006,4391785119888056914948629195554268747131,7879807271528807347859330432,4991683760158820886944415487361,779403673989005382328854440926159830301278270973784784040879525730854213032,111273696887646449669547,36957490332997275141724112059820146973316531,7824279177666032034937673141,128386078372599272888,36957490333646312249040965513386459014469059,8156659550091542019687159262,4510083166089605104242175311648628250081,4539326181996873253446059066974795830755,4553947689950507328048000944637879621092,4583190705857775477251884699964047201766,110094114126036355356135,36707085047537403764556708177708918623016425,15276268031677930,8345251977951424170941322738,8318655609919902329097786867,8292059241888380487254250996,8238866505825336803567179254,14735224557114873,954805833154606615598589,283144549279841255679351079270186554878,283144549279841255974661129431166653951]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 80665070743732589475942317641662137553475628337146905076818620647452501160418722904149197561559145978312069378924785440963210479016503274751731244638373423789662694977092891651857370306724062363353057907838210513127535589749747642174646248097030243077690079129965415231885348859689131482529174629798176702670906424212402616169682398311738359414611875696564904129357535487040191818067362927185390469157739744299201067313797349375839496580272569138889446073304938487667475288352337957882953370097235649411691027006117371476881636946314487421644907894298521231886466702113653108387162893036257096894835994210694219724360909318793179833168419464974426169805178712519181997996903728680255666449132630341557028682402021168952806253544401127970907477770801509640486825749967688307111049143622897288601142801236356369178987214786128249081178147126782356202179792606298766499571068329209184362959681596021752585115691687111530815042577336623711622903924893286876218859051570645798078374675833557979291311352788100199786231538834214256922332655874860180360496502315756510472977919283947181952190714070883880657154965204485907062575105446196515854963701799788026247624272502792685454887739025836081470248568927809200177692424897223132648575720730253109146465339810183108587801270668168262383295282566039840812256148444002817825219523146287072653405454631991972999796502164235096857785626641171622998680211760405534493890435281951852502992099831481500867738207620232599695534126454239853534377966310587040026385997513618569572961763693930044332631338198740119400971660924317270791587197893721815860748495384761640903319652744052957962359210391704591276155187132526489593192478988334447074448244824868166983371483737560888355683061772610919747716610543988246925072867172013840545839806550254015878059076857571482942324610751110854297074402328607517664572754093872620368677252739059138635943760079817959090513250272810186080157318971385375686650240941344137928282658135253186775766711862463553187686656301032994145892584425611635064004685672261674099217948122922594025403000553450551840557686957668797907538570481433641975679730485668839036470068871610253802673942985216272446399534826573407527823053967776524348457306512493933801617723215105398290427908381072647265652471553375533254797025139696135529315144741938502752513899167342685669007386813831480889580870472925303936456089205793318155737294071881363791241504200632806227639595669465280691085702811387448339496913710547965772250013166198996058752611176220982859552812410752700429664047533525652108507126727835975891938384410689596564765436438622206564857102789033054007332456432688785299591487821577615378619089326960100143466232890077919886923547206816351364481641627962055993971319391386074213132666059378601002813698423307254519220825500606978526812643287896375774796295120835317559846085726021)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [9833197860365142662722582444608522269206364668666198791687,5358039045545741793034449819145,373572926939855612847598104789332007493302650327950485831642093070,124314375698778887697,2308597880853466532602515460541891543832091,36957532869591214473665751888778700026648106,4338039321449963725856814863915,3961699507091521129016755230254,4337971620718603565688125330991,274454940333379726998607414,37971137029051781328765050830296631,123918058931033347641,4912455596463784758257938601530,303467979844908465599125055,69235813991036703948121926899264,8451637449356935600889206337,34400759434139228051697736707479106,244591987919657472651088183427325138499,27585869709377320450984302746441286,3723878398533908730527935632967,37970849813664483375029323816408649,37971156855437289494456716139042378,2003697565037972678541626956961000713524811,36997363477330665144080504037938764,3961659608259324778411347678798,2614616411533125878225601500751,4912437462133768681051288770128,4516285764802221305012859180625,3307908780684068547398021355091,3248480404358026903089244673622,3307908780684086572791647114839,3723878398533908756916214699608,3367337155829698736967937300057,4120135278462438794664872515162,4991683760158784831759117456987,4991683760158820886948710454876,3723878398533908756920509666910,4516285765982939033117445461599,4516285765982939033117443495520,4516266421989107470946063881825,4516285765982939033116906624610,4516285765982812925730270484067,4654951975344502349295367427684,4635142517454610866996138088038,4635142517454610866992379991655,4635142516864261006841076127336,4991675297235325671585865274985,4635142517454556817199781779051,3723878398533872701730916669036,4338039320564501984921908876909,3961620920271913868842934474350,3961659608259595000986596677231,4575694797429831507103957063280,4575714140242945341170752362097,4912455596463820795857493038706,4912455596463820795851050587763,27585315112239720600590357585598069,11107018054345552226680508951688139331301643896,10527187777519456040206032219439163946605876857,10125714474249002219938788087332641783094023802,1762224019069,1774036620926,1810011362943,1810548299392,1834173503105,1869611308674,1894310385284,5486784809631421341623958738565,44947780779418154409083135273932422,44785719597174923942692205560665735,44947978874004137306083783570953864,44461379309302662587322272380753545,44785977091124784314196519618745994,45434994447018386152554990564087435,44786076203709068153779755927017100,44461557650050641426996599906440845,38803181887362579871762539768573828396357262,43486734183713736334517103643924111,38803245693227757678421519636638503999542928,4736724327786593931330864671223300691601,5397653126802873961831221794451,44217812128272677170821682524657301,44217990394058842542234905365321367,44218069622222537542325996582737561,44218049870799285927118155486926491,44218168734806821381909232891008669,7883151592712914041070687907,2836760639152245844196677129530331121489573,138792244902,145238234792,145238496937,145239807658,145240069803,43893095480028267547037878207059629,43893293574614250444038526504081071,43893650181148394655126076870432433,5556109451831402637018309695155,45515886342906384077954306606962357,45516064608692549449367529447626423,2891205817859595998350817066719414035322553,144158529210,144160364219,5437267208060006130627993769661,148459919038,5476881289317138299424765744832,44867027501375695995801217406473922,148998231747,45029286778204909359192795416762053,45029366006368604359283886634178246,140940973767,125503519517135869641,125539552712201344715,126296249811261003469,126332283006326478542,69235813992955435547764557420241,304718471399322379978114015802753807876628780755,124314472455802132180,558093268712135992523297119877666518,127989809983096886999,8615846824533484254498002648,123125280256248846042,36843219267795729181776880734129774940722910,306680969643900299284082773380407430334061319904,554523564621892117937061686239762146,554523564621893003380777224298436324,306681002311007523753596387750067996978967582438,124710789224084608745,125539504332078913259,4586521565243464228630873813984763254510,125539552713275217648,4601143073207005451210001295472451393267,4586521565253371375722615702271308928758,127989761602974455546,8533633080181671171888518908,118296880485785016062,119053577583770801920,119089610778836276994,120710959421247788803,36456603330169700518332240666495774925887238,120711007801370220297,36456607317853687880333414295604730815158027,120674974607915554573,120711007802981029647,2447292253284708053270517670192616173474352549959442,8100778310805555430850565909,543652193074331871110774166021543703,2463369306589456000296122675194262613427158792640281,3049092192575986951805936803254530428999451,2967424424514961720574726897470906058250014,2989202495997901782236382872346539223783201,3010980567480841843898038847222172389316388,3021869603222311874728866834659988972082983,2308641085631612934034369088898206199453480,3961699507091521096030601090861,281815159004980933183323050765439997742,281815159004980933183323050757386934063,2308629782568803804637782431802339120912176,281811264752620426047860531181550573361,40080557174451183692190109838808883,40080557174451331428278888808519476,36186334530543126292360011998664502,25962752021863695240988311486994233,36835133924361464179372770690438971,36835133924361464179374987161999165,40729594281769217737377141439010622,1393964742615279677956582763721224544425794,779403795321929420965303165264967524356052854979074974616083028019633035076,3005520094411442905564027346306787143685958,2983742022928502843902371371431153978152776,3016409130152912936394855333744603726452554,3005544026357473576047363135114132470994764,3049100169323353699370675084865398802061134,2983765954874533514385707160238499305461584,38803229741518084215638617454737763683702610,2967408469316297797656129390274429104002901,2967429076082324593615180072895991424292696,2967432401262328468139465179081774431311707,2945651004599384531953524098020358258759518,359576538647385808303968622836295735137,3054520755248058044302753289776961766135652,3010985219048204716938492022647257755359079,3021877579969678622293605116270857345144682,1366734175297402195261932015607700364072812,10750206116544714448488429659591839153550268271,90989004122527890414204376580424069034048866064241,9278111914186125189591546844328878103845934962,249905248999732955276525489797707044727,199138920914074981077034114235669564068797784889210,5027127198376538743491293420071306101114084260039956993920,8207632574555172661975951406373918421694551938,9833179898875216803956658095132899612981051190829436901256,2447661063330048512720323292452462393105861654452106,19721992341941682805469672339437155862404489917459699600,528804409451703547040136027015583638,69909253375505328485190044751770,8533844406189608695457748892,271177440578341782070598846770808887198,69691375927705657841269740214176,271180036964486970131713954655714940833,1051738321682768973371305,38133128897534620452421466362976170,4269898485917489068,10005346179083137239206825704513470441249777844325100296112,8424816769656296485252339633,568949567110239497726448377653204914,8478009210553279853588748213,565379863012743101186143503030163382,567164715056655078543100153860986808,7879802549162324478214117305,121467608145554380730,8151546701669182551683340220,8337787474496935696628675268062575897940900974667487090623,4601143073207005451210001302069521160128,4601143073197098295116248308012542859201,69909257002875334939249959606211,8615847119681389467405227972,291121621600943313329662244648699140039,32453915548341664379848678221158344,68344497162750221343874805241803,2463651767751917338978543133861146590904469015336914,317876058045839865010221306329915910777189341139,37197091655903555151943967612410664847513556,37676166691284854024909020172419562482014167,565232676908339335781865885956937715,36711272118320581805234073728503995969935353,7965365632176601307259181051,294727530659368134573613321104687364525334304765,294727666776302586936353454073241758413459920894,2308641084900990620323822835560223750756351]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 96769498685579726611212962176694599631382551775845455808537041599042854037754029148271950749433824156323926642151587879432513575263858942926294727751116267567850820936042124542486388982198930623047409790696961261388975751758701981588150239142997196952438525846951740057589762828509877305951401175420856319205076051070257450044990743760953589742484460622218534667531381548807617591515489826370473565386413595960551898078928813380102120991464324747358695933312681701625844415774575290695462305768585242527854256335004662998954215595404630049171940789931218086046071901195347420304633812764901706775326028018910391983664070864675572771011001879250835635851377200487610868005215639771784460926642904416091539229419138052422144983097462065902227984510811472302677469032756441882393573753926505979215811214354049922779473109484789743875637003799526273411479428732065797454831960840550781419986777152538800163240675809211022972952217428391349806461493883196930778577115868371206424268938696272842705579935806190058778331974051580227877575342254228327121248920271105700969355270803236230122869423637842817549964835928113656804665236707618751632139601924383822806534560624973443931734976579063644321056906903296831043541574911781952733993431781697822930073565460655873979289082553998401363718403441011729514695368259116767784034467100903372166440228313152975370705275219996464149122001607885080442391146427847416423815014995331383058961465245944538528015465017304848644475638475330348567276417524049915794240313253057286867564024170044700128390784046726142366663827984270459985615799245453990951343784682381980024395828309867184059835541941476674626579685085626150107339880671669620921027549083227576949231438631438188633333159341852547567292063718881545972305852313236929192622363339858740427619886134606389537762694519324922958175857034965203571346875236989309309050398234714788531530984877047169366768630682986780157752624709744811997375234557268054862810778255047284010074351158788863774448504812971143417580161767143386134753456360301217196837532021801618428779990536004689965729435291217579847387911417834635296934972593830705559856592641666659807574367560383028143386847781608070922639064172275013793744092640520865082863660003646922642294576618016191566954414444702540772559337553160575876230749003622843329321484734287494284459539636988590905236465848682951000590167246044290422484836261834361031269935334013910170703092229875386628898173610883243130357908018557078695549009346466147909648527822253549465118327237784205270783665835870807138703635793156297479959210093186049594666916257280047565922129953890600576700153143636440760209422142730749775430427154270074302338333759933412854167768815561096132859912906105436482405343064694791542453162590795676094561756774832146935858107903940310573530873145607380041815130758557485081428798332348773995119259445657642809154006154799671861499725498201689207387798980343034061793127958605453795460540478388173072213632974980715460691314229974366094029334962003111078149557488621331035009592954311774249151812599008122708073503871489543191319624992818894757435148477971464726566108044517079769314240786381147978389652759210916608897083310320173260823578473690843659673954062368081757380805806501929951658211413141831028615946418133647075340278513585855701842548841482915809147928346501936383844745217912410557347710994009279885112455332032602366227668659571326001641029690275034489831915452182396845934465254172469337161410952959073419972605794648121897322781577017396243867916589826343953346152438164273001247617090361170768882096827328792253077406732673345677333252867936196518946245608076872632288442129682328818650817528136912526503132205381538834919136237452734472258770875113508571680682675044365469093456)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1051739150345117590460417,8534839054684247048303482885,536331471165347983835383557687187463,233962301564954213651421278132505647112,1017796322570415821774348220733730021187127873902843913,35536604094595250968443156842616842,2529137504543194253900765099581183598892506882873361,1048517509072986083399698,559878120758468183801602772959041560,32535322462355480378041288624576537,1393962083591657975272665940582864705296411,359576782283967649014792691971842218013,559878120776602071095822210579634206,44866611522087620568610942036580384,317876188718921790901629088863432749535462856737,8425041082045989695397926946,44217574414771062262949809348253732,3010980567156293577258751758876491555903526,2308629782568823617723482925987616550819879,8424816769656296485252339752,8478009210553350222332925995,658560318515705160008296009703722559315198462221195309,2945651004599384541626406700688271872792622,112692685562221422453917425194896618833640752834509375247128627,4599141441807194467726730384687411337268,1404067682865635232410713504597366716720362813429361222193616951,8369199393371902084001929272,2529138307680374873697477509778759247929756597983289,123088908409454270524,4601143073197098299838614790882188073021,529029348126754341461529853155186750,528967173823801500350312576574396480,124710547331526498370,21331672708349119126098409989711978563606769079442839627,764497384704977834366853194708091715272974982563777199581806809716523636822,2504638410930206119524807686988434405169241,1041729107541934894618738,21332300052440252241552830420125705649742849386298054774,38803181887768465757996441042413848699213944,1048517509358860717889657,69909257002875335211928843458683,35992595757355259388912373816960181220776060,35988392737945799721885320467704800186833029,8507248038050211569595914436,174754202029591795231754493870240783760577189075078832036039,8153971047084771899872647408,8507248038050141200851736818,38803245693227757678420338630653635521321209,577682867285550191157715101143390853085207546247731925942630040114272490254416908839569379378592427197275080767188851040033073,764388426029510095777751362243333531741329559302237020207930822642928556342,27659000324687955303473348896212412496869845511573436617435077459928325241405332389356296575312,1051739150345126180395395,96069906937343759974831766381467940343147117207918697803508998408870290,37484279947431151083997409745246611,7965365632176601307259181461,567244099596145945448374876422085014,124710595710038120856,567245862637950685594807562069449126,21156323096139764614032066585072907444389180663057125485646493138360155789960866706270496504403096741787103421889551370656174,2504629105766209310339425597183171434551728,6155208559730273670599878962157263625114503860514682444214,173312598803576951718150689464917257784436168780995446051589170159986173332547808856993412801389519010287416397443496715172813281,19721992341941900602135886924655322919983420502490323426,37402942344762236603158800780401123,129096958579062224362766520512937750155816669906684203185972237849928274932706960566075245968215410572315957732,173312598803576951718150689464917257792585307879181835908433564874218640912548575837135675982783202087730968154557698820622359013,51814219850182753675557069864534549336090766068137213299371432731114004067536443903]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 872239076943522453280129656746719271493760259932423209436227753251912634796425899985533553660066042004525210757102407136090118517029907431752154615001798235075214872019474937955999061458583300079496931934018308897426025408295503093228323446054607990577612705606165470984557680099920510873942227733466922571093337552660897504504008393752087060575129559149333691460130878539442845154866477542258650109012308189487205189300393524592154450267342871507524707603991387177579600226226399610402022863604267823893371019118992990690872789791450458255874822605854202420264355640695000148506376632098074932836595575809886533739892020640808051750191284129972706928256840149089719020238472354228075770733560941329308786275353440064690790002474729748859757603282232228278065777065010116920673220063860122388941932138736431722024150934808261900130261251610115834667358557725793904721920133940066883653170677917370147756143278995505282859723422684855093202219640426572470506691014041866134488213709422971379801420476062483059229068613211958656635217562709396064412863817098027092955693566756736427645676899617879776163700497458986369394567804764699782673292040774958119128148522314609125360046342873179409757221228316191143698879830101604289133943001967011613031129161084544469774149774412214845222803141635134211009153573445528825824881830649392659569246280369219016282491408049222601491940633190421713066695604994772065773191762572194730430372567334730059112577008437538301781894330199415870512168137425301978770593090410438198653756657331069844647361881405312131744152250100881729953360952283034674038392160692402723056153685549202716795088520898026131155613955525237756625533361643512272886806564319715923585565849799472554479887377323562372084643009678719917643375477763166319640279419475652998925983997948038191821025346390442954004770075424591444266780123979676553658951167339863429109500732166774980118226710194768310469268397219499587736841280278156738208201974694343995364904913501739395882377093205977944542892438962794783001459028757221334927660378055938534275959511521103748589239660910924884246657205330866225098877787726510596403557326008764405631131440888146623757388344692436893782754620266599941729645874082097732655717897960049713503359814317250848308236157762058098097718294163863104929925695496723887058035580601230357335597327270554594343001250754001840754587499276283020155271728789242912085307283608520471867041860621910929211700703246697070440900609903000126757507067024336505596610017978258202634180160774745964860903894410606576919615038926072602988314188053199086641551282439457608182650971460111385634457616615451542407261047971705898029502703441250807717456346237831804328008539303715939459348683796850185588364385093556128307316445637381700963974492680672912574168471049299762291085443036616888770656867356163374374389285482652318151581813372209668101830349673081889953421396503940390629043188478319552598301809648027356755692730763429345779474)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [32453915548341664379815691530017323,1309861528508219086112880831505665932816460311950301147628149326,1834172783300,69691365046636834791893442829080,84776373169674659487593000168263226163538666199834,558077341935084575716324449880415004,11391492407305896442882764830329341367921089474029659288993743870759,38067225435891838160488710591369944214870825,68560266232704719419555097451310,27585225986601521151303505958017839,38803181886794910097021160862064380637223730,568964640277831013816945857177066291,51808386821037112787391939055478507621340091188928081317124451884873239733430229870,307071221517524085315119916800511417201,1222575027847255809486380360858810096941758944962227328096481107572694521021911103776319879089759379466165617761395799111008303019851487364881273,2529138307647707766473007996164389587363111691721594,4677450348870318467740678905837886708605,308768000409546273543840592496211931698878585826,2579200715587405730527114056691923492225539925580775,3544854090903413208505926801012781010624640311760588649586196849008165899660687041205476334,2529435353573752194373253251931781263538371350862832,32453885830527166072562766548573169,315253780724700758070231476203693560427266071186320863450266318522971901175577725741008027900347396860340335752092658,4692071856823952525224060317288225381371,2510068968174556502761353917886132627807228,1393962083348219518245216042891801343302655]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 32743166998342769695114476189063462684734123521395312870623691915439696434991046609744371263125255741816440433430539815941787719783706839607280666557733131423298526051213755461383650916849760335510603853219244362538140328608045208668397662353695377600573365513095933829870420040084601175943964556726225033189476168578523877469379400520337138641476491217612697054830836911142159394367383981312408603242665885914690133085290515059998747135307314731170022707531589886642838384990059350102464990230392533537363852496051468253582117970910015454000629165856368461301840698242662331047533137258981640743573485758038585727367526781478613718380603694355316413287820172583606033324030987582495109457627173506143979553411644412305412493812976700737851730772592387447798798625943380045498055464482292945315093845328121692785549829175905033143955436434549610906442114808819277088576339287136112712706841972322794328174147561689194962935229873355426469433493187415364138460046249503416183897355210097261263640871523458729708133809115351250168534663247577958004645726916698428892357504290360628435136050564352526688633433029528775195623702015749606670202798229636328048165294713577756484911253455403513283579945685207900450560952436217459455317449957091610136514643594956433202845718505332972156790402811092954153542544141389679628914663626547000747123266234240845826595771946444048882782720079038976452897263106118243069462994117841289032499961137838736830566006511032651059858944691363803775780925557130380696308526997065507432203141656449084414924475234736954246005825183297661088707027045950062285612464748617679861467461309216060991930087404499802747134036827753699623121903691217084184025509370908410708689721380844875956001498722557882435221367210714119496633980787754594727725060419198253370054091407189331893151940562806299674130646574036626470035840020837941353167914565380475715739057041023538647288288667588937917215826871486179610988969395478388065551941322687447136733689077039773860979057602014652317618537001325200020626526426179100171593704781930353020382821854391237692352803851952947789489647959828379120018527019088358847339615013655733614294559906583743415436007284472705588763945017179931140952071520072728143434706500750439163060951106852176330172914983088885270440068368339103565333052893815892818060521844437875742897736787591600807056476970349249531537582309426859108796863484989244300693394232190814577595888487704974109612400451614291947075299305102119815702721821807118722933878849295517077084128143438679851666985312154640497344016291335087042946644186334013781752951978224906633537225659234537548592748780742995128201086058719802960074708225698305354189263549752827972243861682636626944571177233565377935859904100133388482159412221018751489816227346204198987647468980862812438186713983453461667660795388808199854751439471002936567481)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [10750195229504924530900638385899874640948468740,225978901399467791160198382917081766919,27098388734990814663153065205898250,38803245693227757678422257308210083428473872,233962301257902770176578692055997324305,2553625111140436626084665867637398958873618,2967432401262328474184832146917868686908453,364890610667323539171432352405479234602,8315993670584956700441746482,8524416261178747982779500201718692470284829462849610424672441084437630570204097678900790953055632092035675028315020542,613662988083073577086339528817298108046023111469800943,38803245693227757678421519438447135046409714,2582558971696748610111336253060655657727218016011771891855589094056825412605729539879468002703738302441974025742670994932,21156323096139764614032066585072882998961482569304506535349194477822795537860079731971393741533709738362272466322533994569210,266525142801093893509466749988326612475,570977825789833797331625842996747772,11419293827322253826093745420911149172354457086,231021329818067256450712418837611747782393843847494117143166332548683829036121665754560769300733439]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 21118763007234476701874066217818281297261996774427403995363845091693725211565728216784006231512193518259136522445984910032360481274790656602033427474359374132623778152650872622022719545107816619188251797399885097088308288244417421204669344152187774542600250757098771083646258717850589359119794026000178527480745183781924044060358548347392710881394349063020891256164810885303034533603712861572332701446176107965795179121555331259044224763392699317897179803406516271738651921978367884448689091360381589033220474422732414587736245791339122506197833620849004209123563874398846912770982316797283183828644225942469559953120073498391051848100182436968366875471203593276267581836081247220446003880841187298023731766715765165809248084457418272316883994808177810613018825083703085313836356800662424159700368719821359834803164256608702054289852192933336355430378205399810654841266334428307741856973955670217084320956359281499861610624421442963824136854324725191107154299454426511049773310600285672490265043247026363067299713656769392782525691438348822883626684918710861088448413114179327423276627918837926939731932159608335478491137765602699985359279993530520479711371197624863561828552896066389092207555328226330657696662323360755794046805076289015708203797993352103636744198569083727247830852798173535491158019003067320910302112360337204562374446402971115180379333493935505431719611311046096990413984849206518624907686527863439686013176854896834885768492892949232570044905103325120032838307867910513391207084223356703533365605111731713842551959915950394505241865794387973062046319660964111068643885086028679554546667934385433580760978899016555524472449497248173816434820661044496228038445616585971430385708493718457007916267971042420128509995785818932421533173444944952353898679030213212456033556125362297054157720019105054755009223148199972255482455920649553824079369481289438819363073688528681096478402274496026486218013167324078594884681404189460459658799938032500063731066879486987833642937404068965776613773941831681224245892471370277356632891629192367330996110128943901906800533069119456583001421375522856407742157643004014133600024631662224785784796938411910431783335406958282073508491069786808841183994619773817067060035422870714370433463071174751446820796126974843171393468510342007551268970454629174440041104884979276807028115844871547873928506865469281683790858711623523821611307501837530523617039352614593213406961441011369579902809185867836046557193801039969448194010363628276763199814887839678160810952594199421702187729221563630759471390609857665875769549370956390829705948866662845213395822976833839807102984218043368442135438319637165389841209591407836186110666419442060779415597145878189109683224785611923830482420462882200166507334903402841313183328078033115213101540786378517583053509442757633039972339397126884801971170713825854280791156878778396017785670097342)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [315253780724700758070231476203693196162007489343054671892342889227884148719785473112375094260726742406769666789842521,233962301564946960096539601573296217691,123917962174010105438,2308629782568803804637782431841925297610335,38803229741518044597930287319503132826181217,315253780724700758070231476203693196162019249808469094241950983197181430150555912381848998135101459261714261738626663,64551319513147369593760334847592,7880733741073656191928868457,985574056089770304439594279225908591337068,8073828112005269128414157296529625817808117357,536106195751264281188677644730867313,291119349327285688964126331932235636340,362234994718233369408034506071582580342,2463369306513232750105832442453505226757634267389559,281811021314183953288591506789241200248,2308595886605814757216916190020372488527481,281811021314186371730580589601824710266,34400759436557670040780546606636667,8151539913789796376506343037,36707063115356602951859854686460380541197950,36707063115356602951859854686460380541197951,40242836246226749388602029670440576,366887292782708737477606301156369899138,302790669853554606822481183407379180788742463110,3021869602897763608088399082635996689440396,303082807224774321541270775560430263950,1369237236387061392,362231911494812392124038972763471191699,291119349327285688964126331931430330005,50021930196620957218560008891759213867010840393587260508085913,9144400001793235046122191244657970749312868006,367552068663488640325878106104172781224,111292573170043260181989153629110097723158288897654837595020972,12114042109961837258129615783604346960379420986090258177711,302790409756201349773060059964313515115591868081,2529435344557651205417638598729455035971168517594804,4331966777151479587148907540714623180471,20721134342739961807856332660203071829789325905876852412,123125231877737225917,658573107011887293368511523666604914882548658544058047,2521395088601176248318687021396449200154801662074568,28272963882774789978893317655406653478521814471431749179890995597744643791,8369199392813455730207989457,8451637450077722649916710618,329668097495413062167505083074109415132,69907498015659915682935819312868,69235817621356081910089396625128,70580937397474190655024633323246,6106099851810110820508804674604603281848791119935264530161,227086119949183062808325560196907311046901635624083460681573807446917047492343,70580937397621764607614309736189,271177359656683338692977124710313369342,302790409756199321462746027604720534849541218050,171016477228976841759180617838366397257465014099717,2463369306545899857330242542199544106758859063926538,10883923475451589069374471280060589854799273742,281811264752619217122040916552375869199,306806014093868873568729236397474122205207633685,233962301257902770029094813657891577623,285799435468286850366381116358019981093,32453915510864815857366645963202343,80553924677041616943078183348073366783196692958853518541102889,15100468696083334808849116681779845868161427033088827632533957779674068986397387612088205046931476506058554,74910434220073885225934301346853932751276954034010,285804384960600707011213509676953444201,528804429267223776993679060678844309,308768962809821606156657475602095009107030417305,15962313559926872559275950125854021777932480729889989237663040994051825583019997818827468209512642435456985,229486129876717718214785700502439764723223781621485122557159328018744018057308466546923723634614268,37971137020589743637643367998431229,126446510078,37932122843160073030262551269390978215387135]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 3835156877291558831396459968503249980177419827903139340621710159250227079413783658862163570237708569130291696249670044880102581027949782600010979843612722280052078727932542867563356054347306294774598034728773848109113230265939662222599672879662400747366950577581163302834671283831303922559515757872529262247206229091175558272291737600797612704197917038056043555438884208935023456351875569090183446924148911624156112394231764709183622339548737620483517847049816667699574757790866192931729283176540173533350308752787000182832794781147943563945577622761718221899767348315146973363461378504192876187884119315746045033086545470147992311975424137548802220213018704085304884966680019275338457624562845553417952468479051517135617490754283638484935748243651932489451357786320233672905817444080582436381867500421013982891797181950654627233181307338470786784675103799216497566405044030763629832896278532576628899928536490343929161515939263211722666825208902670265502660415510901805785102302499344339508325748176906232296740204950654848976723257676485923168488787488576100215751998856339781122044722717787193686276151067587759375205854486660618712955577694370405844331059539987329540433631941380588343348644226215403666068392455444904261599420700734264513389258173597746633333918012703729873308009049734216697317079721623183363981748739569282979424979914626136807870000245794208657480850783681842433162033534691363259851405365919660694677557287730628347538998891129413079821241355135297716666760318781549276666509355313231667212243668025175427152382541239911726191009900719944577215837162270508083445495375736792978891945919909413878900635536845124306835796095817636384711941571768129412366899307186027276649370880355848287813242994213593896112866891606400477332649349725896324964708612265178509173370029559460836752550473983457982775681230963772342726881881562568570752114164770686572231363883090008421965076176188383818337852273715886373222398760237338319098069680232114532733024743954771757117564770979552341073142320716442398893823984815359114875807404979543965720816515380300157023578513544230204132185999669312672226565494349218066379344039343655832422358520878557097995410665092513506948638231581058488466343640253584740015547912216680820383493384140797617815937579040466196005376868790474692746433062744146567666531575109950532799259559973806465850954407935807787846406515763615570432361411460482211104668730060404563658039047706264555853267291295025594824033570674285400017565560004599947331422665341198491687887742785551351130957485657877816019248654839274951749101463970901840845522554333372843600101187860902266138347077548035963727339058000130080179627912089490322772730435079688527547399564615826350793602989848083801219657562495637697949405622450903102719641275513341173716599717134304097277765372889580557897862388287798688072586049976377648545658373032586363788855719869008983851678910052872888202112902183572474766636407936537544333662622269912122592152562245814584263239309206629221717163589344681046780061021975683528286024329694461023570660150889913673345813718809697317831440)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [637617001167834145900159624583708732914246935519174665,2967419105412210899094883944179756536602752,985574056089770303230668459611279416631448,2967430406040942752696154964602677319803033,80390663881311664796666471794736194827880965709982,1017796322570415821774185911929627829851608266529939615,364887933359519907732695522460077662368,90989004122527889765097938574527782651182913265825,40242836263157024156074383848743074,120309333018770788673439553267944399054,2463369306513232750105832442453505226757634267390159,5387806432348279205700546339024,366887130226279150138436812913452687574,35977482434556397132400526019354019118555405,74910032724984567515392592784740554929069934616846,4736724327786591513478630894235364532504,362234426592839871549865009257445630355,8523184196511125708978075642267423482712643253907729131657531091741659242545267736077487201389868949040347766316966292,8615837084598515163938791829,4516285765982884989921915052439,367550121552175152984178522314863157657,2510084923373220425679951425082609582055834,8606913459678463977303734697516008373472075964356717678522123755645078846052850328447501799360667810981825803932770716,8663553843585781041171385817659964818316878089558011758107299427413682071099377568701409807102064877215485331668836767,559878120757253355600389289494290858,4453598765664889211439053914544022593974,4599141441807194467726730384687411339703,990375618839098591268904171906384888367437554724456243037032504502448195184576132663240028354515066915237690188220,987068870882553034084035783226105501832892593695593328659076638814530844877214763974843140164789312581368725742013,8029427806362557395177259812154568596290028312986294284237547883922606855036126524596964369997618763152172965712470463,1053955363639951804414328190622665820372552032688502278576820285683768157912478812444689287638787525243718233858508,2480176932252463298390207553230790958544143329108432,4601143073355558255924246935057416069586,570896480361783624690214555511235029,2003697565037834008704012213307029197332951,4736722380605930410362078749169836007897,8774371986013140517784410414047908794792317133568531635303445306096627532278495662719015341379036699486173276154208735,66682525770471857226590326988231165846024158814740092123829204968044025394354145316159698536844415539203268242629044838882,2504645057800341886315318076258040196669925,69909257002873047104041111495142,30506011848043777960063386676634098,2472506591164687157612164326887615296999139970195957,1392033866098258841412609445908933231177523875039763785032671746138693944849893843939182154169888149917739183269525638139016885936634,52822379800481180552762532110577801994223529492867949787608518738299685781693178367]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 147074375685554495997929035125184843904610376620896283885580912163101918164047139042991515056570129218076529581589628477739184336929632497962169341740269114809880247959007261961992267471558705732964827488715431922772646192537704735398751487596068880484225684247270119061533741920418649896906016108791435678885428556433367854184481314286209213149276981286008420511555839544747003604036651897088881908248527468212547154221966983156105297774218198648562476482365797713974525499237635457802442752694396597222960919209594840203861435096124990822839693479376026171752576682341206325738528272477711641433959241803317088336072370681121808816950189252671552952195858664706244243773407683825432670205617039907653718920880875000626037295746767915115600959777920821329475007745249663401746716069573584207536939480283670251783429267323272736118353992135854562019877266672861086636194246905909750567727132743273089618618411365216381568660602290990490329363427000215160527612545979515992579449369558423311684316788780439672439020357859323074161245806240053430502377928260623479893138214333679717766999311078968748484970640111918589479476589564292812251886406324679848094228942640397979391865888630691397387346845578825280090360516541268378657442951094067805203820653577915778039339608064622511616580484010847770742082170843224163857104556272889474465467861746089210945617404757335560715821553144411437271523210440372638266963602233187288886375586916706890079410730175390583296231355585898024901442890541529978356002586488823549628118637318524214768347584246013101197781363993611317314812235654062983200643801089309163468120829674789934723452064886787264917221600640099786832622242623098546599296086442260908145174258157497074247296998618066545539578841025862735926067051102322023552467559232327104164085170250253570631607517163625960325702437344487707638865848732158304311351434352141596242937610410019350848698585350633948634007789465278612836923911668664199380473488180112333568410283820988012031355917457710095728824280281754241309494794779623565848827812348847069052024035498556742525777456868257574755779598385731785493357407449667764293710580111439322938431266539528409349433847956104745612666484633239105604115134843766806384986023523868533113289014425227265784023653247303812740368161564459992487537065640586288623219276221647573419474551746607783164244158835809631847195696320667383911968594205331273655018087661319699503645149322978437077213244478342281498452123032382557963272442215902407699793431776863477427435991148277549339307059355166103393537245212336365166519059133036985168403948341455681123182290501422089529684443040705510596724893997228550800104291666370746512917210108673455860867277665947624606787223398680539661571823187306221036228363838085919612221564948383456694581452200013260549754660132280641532090420155802857781100954254223461064148286424283724663585082254166621198061092415884222224165591680914627090450304577763525803269152521293607735288)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [32453915510862602248077800548442633,2308629783948037374292110761820629276828177,90988691901198763840966729332229237421823895904786,3367343201196612512266693288492,281815158975264327168581900466495169069,567164734880621997902429308996133839,362233209648263652449639572422368469968,21156323096139764870926312577932169827654618356730540905881547410274502571663981365166012441238439768018560421849635456394231,11419337386788289903666587921644752634421617661,4778408284619959641740585280239618812604896293205561925382344702704514336710691798147693576377717114118822786982855312699224597503]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 18330771999120033949638290801600032604117596876724216524304063087692797034511053703318742770325913361703047413777487757895230255326658579692640603400867359314416736674008351739499020711210994778040680550511508073065520669458650542314270734013241861907693080509805445940596825316104287013696649862926604362034698783907238735429887009955769829686194854027036752861904421957857097561134149597408441170262452299056530644399857618748896741319833987669209083905690057392957571794667767871731882722709504380318778724502947576841211648706149469304406142686878748960288727426432024829319139310660580590755842112284694100129339350352377458243057468281274955540793445983228947867464792987583913922301191715014691681269078860446634836116226498173739927757818345691832947529698576486660656000383036506059202067308596856252864306020901568418503473635045503850429341044329219389618196345748916041044438830605618235930679620914400080344900565462827006300175376749581613231148013156632229153034238133601078329685597279023207225296013624985769528127667090258141519489608660914357082341874674356313900320043092640041278586339092646317086691336117070357469837846525711260691958613381212530213672757541218302166402798557710513936016625031084861776513133395697338173945095553432861176831403145870549993591877038197849330229995564887434272596672550237204202341334791158873223742575269634676234719597811672308788639960628466055222324280030732828897390690000580927149149831033314266344149067425398284819423951160937355014392223823755452631484820761658500200333637886560038453956962738834737956229796297142795264560304523284893602450829542206342393803909933202208593818440019453706988176489578007692019894242841782628466950857723289117628950972417516685238575601719286382102761969305449949055383550921457563683879344258302842495730161862124187814608381385917708353201903584870508011434057784646353209429574981000989574637213156849751412521644888551601967410507574640809907829873038524868159125773653106783696538111234500500262426625529865549944143789732204485535648438881233114436035004519051556353223694755956057020444814524553416999251004474962226510470537260087029852945815414373057107266519692767849580923931525563992868980953946185154601176978427017789982190080117622770807836468611174074189156711166755378423532510293601776607579169476482241774842146355178299114267287322747139605170212877321149971307825537687573299350722544683040098598389980588058372948283337516370830219961020582285494946055990402126352892145449392373776184120166071972330125582457441931446849516403690328390134767318402980397672738743836648030524596099679201101083039701321020271993389252871524569208071468236459331184437716127758336709119144747414012128099844298314879282428226389558882520715817168077022583978146865824156448298552703299023606473014450609343212026365796)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [745381921771748464978691547244665941583890739371451434,27098388734990814663153069501424683,218001829662727834747757170540064908332,367550365178822037176870511019734180955,24309140885626566414948164072607541318466512213,71193745187807467962190923953196369903226296056182604564216430173977817212660089105681422817946360201103581051205617558889,294861819739838949280120990842162060450134336874,19781855449006860059432153504003561912835917044115154283,575849358922219207896886239406174931444788841708235843708270949879990003680517197603311449374126725167767537599532181116527980,24759363823128508611724815943872723375048554046322029110120325679266544039968690640587446816055360538104459386494182001830779497528534381,65777072589722070149929123971438979243921469679033309594074962612702407010580585688284186310455034007174028509229374088558,25168210605544787487658810585809725925622477311708645519028663916305653639532476972458429282081852543732388304897706726918392710944630127,24759363825161338620143161781434889380257724721213816353762799146373203759357726862661550106405730473119384344302786332524612989522912624,24577654144087436897505830829462888246669314381041986838692426596578043937329377381830002343727289581729193713901219788041229339115758961,24895646085966764912121159995413890230449032476342688490065578558719573625878988973285210928414561141662027317103961240887150727328277874,25077355767040666634758490947385891364037442816514518005135951108514733447907338454116758691093002033052217947505527785370534377735431539,294861819739838462502290503202071885714492859764,25077355765007836626340145109823725358828272141622730761493477641408073728518302232042655400742632098037292989696923454676700885741053301,8774371986013140513955920617937640024672542822935243819861100295863383835816211876798712854020909869061453788328600951,70971833088608760804672317746182507553887051825107255775362333774923932268619878973283637115998350461880735247272511645048,4671455130719519086848556041185486965561949730252342952348909720185138367366236096401791120972358046597170662872826003398781412729,69610105912678209768006109631355754248362846346901711341849197187763046884258096228118650390584017407244171073930659997053,69610105912678209768006109631355754248362846346901711341849190960706479892686787787759894184770134435378623157783264077184,37572784663285785039942471425247932521981313,8029427806362557391348770016044797270986507529178870800057978834558399293283762901401878211724258649642165928821106051,4763388597509622342585714003555496119876150450829549655420384360513661211444334811067132929922376888680378048296988484210826257796,170160738001195351681898745655690798472,1327537846995061403144770556893168546414431986597494825474172297,8316000163946783314423883147,281815159173340778526134768148231234956,24130773029678158085765688590913731011162842524,27585315107403574456169878897960362,2582558971696748610111336253060654662959269105124690008266569562894350831819456643511125593718849681771003072843297695231]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1373197902052810797507949990898474914131980226526338072487525532004159965566638176831467547903601968614588543294583410682261662784011039574369223313592167263080380419973707178189051724115703669320318612810869920500837825737982492926168581734226335613583980458184140683563296235075317361126072541458942551057246927803924002968954936024611754386889714240672101147752279177202550551091739154313817538056815226956275227561023970832355462322353266514486818749522457060386641242164061516257123062814398418296301683463279525503170379468447795902672434507169063456258658376388234834016842476807254404775075749745616638716620046017102290016956900915696257958757452694868548190032878579081445308595159449678005025129049018443070953652920210765767938025826683379515031988521373397151054426796167688885518400999969940469587404846022984438002039443072552634841820704184875805580378450754117836571971904794261703080435057812222957977838516284820273068469493396119384012297455362648041884128341565141462144123848742484951364583658838012056897478791466473884822880469512356483606340014658094060545259836381487213216205827052158109826673859667918516540828324439359078810641686672028962554536457319061215544612689051796390913032458437934212672377256074374827509134008526510979304151524019405937962830122912264362587553841330656833698521701014194813862277220223243531993710507760629545524510237647806622487181785147222303556928059432162003303669172694448097107525128979189667944423862814328756403585693137755682300963579542212641153218857086725407802993270376398008131126955049193530119026462143247828489748168246063771153843373289833741435774508066820682658720576204720947129291918700508284055747177093887783307837247251807572689167003105234013367986225407315467534634986766443720900922318494130194052376136022848691889408420214095795730590477525073269642982280424220993827179286718638495038516438108553667731520557580255915987936622412154840091298291875649954888088306083419268874685592785555435887371043334101303851092175150070892834094490739656768187217225589886175856753725385711725321311617492808133378946745927632925764607154056415370590344168784576249573176848457290955248424953775434185626199834906129259418378999040303544089759373513474968763283413840981789457348834113904905380725738666439191568724399861368596363411416172461108814245821362455665971726297372225803808831489843296598054867260372153626680269431483653746746521570547268390117485343449553646032206608077034589811335163702776840495600445998086213292704340269679949959298709156219541066646119751727884568830036133427318119590284340060323781562948882398280450052691402640296796740528067611279188228154847324109474111527323876090079885458135399826382744701753346798619492201943356119543950988770555384597391350641383356109741685617090474757163476472729771334923777715162874696142457072039602195399825988124396974533204240682074708469097407091905036929421670513058)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [34401264525766285732600836907083266,281815889340086509986270030249277531651,165362955629878604002873106333424352562295722516100864386568,2463368503615610914025252852891290871146131002336781,4671455130729634320626786686395764225387658473608865767571583818009351476198194437044643229286909173289419963876762434397020464667,1038482426398829167846942,4391781955832158745288043059783068132896,300738741176666288055924442641004359240850187809,4912455596463226243725028271651,291119349317379750798204060474693232164,30506011840787566585062228598957605,985572726537226255304351799513494100125222,11107018054345552196965109353937325662500136489,362233209648263652449639572424784389674,20771574463036098655009667813746219,9144340114755112942618933269879630462801356333,1393962083348150193603015755314243567003182,126764632968600561199,69017936546041208619382311560752,2967429076082324593615475382930757362558516,2945651004599344926335928168654102345721397,34401264523347253393620483181913655,24621389435347596529836554104179475899935204925,32453915541088109462127916481750590,313496047049558924336700528650744457482150592600621040295618724807010274301770644699660832149369425529347508364170639564721359827952051779,330331980821413756529570886754030069316,294727525214185487720195168745343560327540876869,71879661469590678561269235453733281778967918092352646685616049221111732108282329801980176213318819025890232675009036396115,71879661469590531770633382341124026403535439328880521123849494842979931468920338938341387504095584282524434796380260771416,4823762425928818223718103047385068197253145582785162641097367758819317231575106712415329523211266595865752301986638100521965168223,20048242619462265095868817140880214923175812755938715233,173312598934710525133843688808068531981855647094761637585597652762949499930658868156237568306485391916337310557407856041694176869,69691375926674459633988532282985,575864912923264636495653336271952644422879839331456403817876654138849983322217357135267403043671287677044721901858972256806508,4762839507845090441194192449158810745353395406057321015942670784270279241454628195013133570981727479530215917586843401621608703599,2464382518668588766438062212812398433922353744422512,313496047049559585523811511955417601239075859632371325176309009502152740204342014188814414295792577478220277194319207994926676915389572723,528966856911151443292962202398598779,546200026307794714331559441375892695784296470940092573932302221602170674093287420504884668452901343896858867900042878306592382,2582558971847110421933529506146118846352039131121264983849907595330587940839322831421752116816522460964751660161297393281,20048215946388263435656073983938476744838397737595676295,69691375927707477293315879184012,21156323115843173023554782170232750305592062151488943793023402647857397251880932707561433594419235998792115129292319652685456,38803181887768465772504731703597296829769362,71887843543191725796653633635232197202319315697849169651994966257524129031205690683786016735009626613511693007410746730131,32454242364516315364894941655901850,319628748785803685970302619973042213110735215260004875786260354260766129685831739494307286690989151023662694882117368433460764000328459931,379774012378217510912927076221708847178319010529417407756344369077133354280807715238389514145990467031284692708463339947197310620,1369237236387063453,40242687682545539761317280946235038,362234426345247027546482342635132528288,2967427747260402916223941404964564476470946,367550121552175152984178522314863322787,4450267987646695043695810570435403294372,90989004122527889765137558700414012893125558773413,329669233399483757972621903179025917608,2967430405716394486055687212578685037160106,1116246472833696930948837299834647030802091,10797845100376605115760221055555564323412695599218803364886644631213,10797845100376605116491685508957734624346905465936059520838721971888,4823762425928808372013990051727065910877187131873004628789448621592452961434330637768828425980182231172673117443854336834280728245,89161948669902673846062434583161526142198214665914,560974005892091982656572966712823612439758548476245504487979526808923444313969007976443995377968165866062287001131825118684859,21156323112147280900127405059658760927909946900145043633486632251487391458551367597386349251303880089591488960485950394312380,3022383279190491773892189354515660197508065601347507696893145506911368529455591198027744746701926684263581686812700457061918844233405,4580747674905995103330807594070056689327286051639934702508341617646171871414804624114001811741560016698127898304276581373333055166,575782331375278376797540166826049721809386830901020063261912952237709933842571185044868642387087270583394602181703917042247359,3072291333684666441364600809830235704169921468704272395246214139362431712996092459242464286011801196669334728610005721354840379074240,24759363823129748192566222653833142413150897551052833861801001025222874911535756465485441469448627105576016559647774385038284780061435585,25440775127156879652456213723728146664107436326697194543314898086954724244142067018603745579492780448289231423653648926850973469088261826,564775319798561982748226759976434421201135093813208199238570585256065953299292362293800829867248398766857633586198081874011843,2582558971696748610107508297253164182451063452697765849790509240548236153665130969141191854614242606041173421465243068100,70285929122958767875455119727153417512347574034868734683097846316232669504082816384525627885387803480315286357220402505413,3000201921637525255015562041042515527880574104744501164291781670266451558993146193043424951453093567638802557125009228487287050970822,21156323097371528576479473714349005589315904562145402747711927937022480261862763915898409584717398298153439952676139953137351,374358641881887794390312986018304386820044719366574016007964526146245422038999852693389564134068319417813225499554348595968845512,368943271385558077867698895814899926469918572109068568604658465968995002441397863723053359124690733601759283489698704069473969865,4595480546700891394961875089684466820632691355357675979876726352446936397323237761090444642185444565037795143504130269174055413450,560971746423448656611557017783548109807849894218389025596202424738665038545247959466171575006709291824467338838215227762386635,560908572077497632959310247741402222568673362557733834185436940108964940094458335532423644597463524946936051970434719744632524,2582558974101711301396409404920020219269802677401920230801894671209587273510243495531776222541673499414129615071954970317,60190521625808869078453541940763335196336376600781659729081268680246339284,40242836246231324685605836648916694,200601983772383734989459049751810835769408929310446,39516261793208656955663276846206925988227226968900355498101167442086785919119838264749106891246218542351857490066754900233002149848832,135573317381,3961619713264771834852264879878,233962301564917945138891001122389862152,310452409891570492028268407286237417691480319459891097816248604983230688669760586397731620340843259017011728417030248217974488174841407243,4823762425928808372013990051727065243348643841674306463818301691063874510228983505191579648128631777683431137559481017226192070414,329669314529127012267150881179784619791,1370333333398321177123316204444763043361739296396477662528437299257931952689220825829338382631882887691002429934423890370168307252406382682778968726284059,4671455130719544945317017863376118533060747728821485505801083155522896854206835565121147706197524683110351823422199156737977722661,570245987636660044781317876121275264350823941681194208050404018577286785340967077523582682749654655072796025780994346416449327,4671455130749809382719450790749030198017798807343309481598822706214470730406830117073689886352661882369304980628311686211975620408,2003697565037834015957714704934199782451001,69610105912678228122719467299960359417825188193505152349902834097284249229269084803081653521888195963940796735728916735802,69610105912678503342553386108541752716332624443938047937701534291019097739929811233826784140065164366167169950811303290684,570245987636663050915823826627806962885987832032589248924295785709905743075283434844282043981239719283313150051763198026164036,362233777308130038105880238570134939462,40891873370475058345429379814434632,8663553843769267654880339571097134677649352919415420483965525819053056019680523108343325667165220453142390240316598090,1245301710112452441936428679915330575607227070869677899,35981706056431666090245471240706087855433548,294727530658701816853314156427919849426086111054,38145408813889346214314428610842840486934774543306641560892091219021851585213479483026347743132940538398681060960076048278444828632911,290802512384164065991721669342482283170977916752,36654980391656449382890054038061219374355331517794256862428305488454075994517371340370977479988510929903686006660303953586652253890385,40891873363220765341764092290705235,95279608812304862137359230047188618483812065914749034154092497290784516058704710906233145178254760233364759765843394262600921807721578211158,24309140885626566414948165253271219629915744087,4209276636240164724941923821401,37971087513869094894774399753922394,560908572077497632959310246374103476384511871911907935355048439393010849508004703268675031565595769098065734761425853466388317,8342596532014333951138768734,588838186762583332509518075893527910839143462682895492495362034746587096007326837941527922688094963066949927106928120715913055,20048219235257563831866067687588548900060335718323562337,8690643474819787191956302345100186325002027737751496407998946382960195793716650839435285182102975393719763844173244259,27585315118283906832701541470316388,233962301564954213651349196349211912040,30506011840789780194377462024152988,2582558974853244927884036037844657988949861648195459598459555829206392461859393671438890510800353621353778285981215074207,3061200655156321259845495374443203042561481297885410844782389345111930366776420584785544971602749679498732800097973926006969528854494,36155786124264999419872228151244039540282890606565647073085308735097388887420883386427100550956374573981792840696626102587924305520623,3061200655238953255944276449312192456065577677863961430152924497522511466185721308690083889830898330803697210703922827510097448642559]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1166624132342998981466723001859095450867454024527336159137962286792398607882016167983086443648758263746795523271895551373314857318839761115148568026834244862637143194758268941074576786419977589712211027680598378683957641576911550035664058534605250583120426489111647914266343786657587503448680715311562427665360423866881803379647103913359223490011212349313218959429618709231383589286132170066556937344630411656135463365566107138375235869758353751052174082407775550678651267755756394185702406731689395976849287137007077582954793455115746102254189698660002135000798377286000095927525547935363425775607625914961194488832615367210094195367658457416352549055755816278310914444326240482938057283356318024855454942520610253256456419065163411018366224297086613145397105780411678198864692490042636076121264105120674959400172070261555452382753068443252142944784402047315201882911333639121828964622600856050543119566627724616112404623756839602934733500913447943847770745976979255032569975379885302491981357657069576720072062438590592608095437144784291466072487676752167083983683767379566363288089356995388852858875016758842753831381967496450102570843619489078911871414874236721227438743880235374552779305260936578210987165532383473353935387845533694931843275705470440643996263411271442325775598051483219112086687121147348530581411426386114711710846466657202375104457908368398846137873184666803173352532064103987452690856984305950226861567360469774057862875119569942422787815339232857568201099737173682099951506939009905499198665400602945865105156265298146251628158020584102556185090904200203751690036675862686752942641752390781560756449054884419656532574763725864679468997451960515615002875924401763939937703844984171271021226848846197127397711613211917405403369739261540973672941689878749373859288853272979527757855866651643662353619639722685915821125185719379045866565490050783474945973820943386768033296471891278856763697078523809301164577356007861901662793280526534750352254989757667608180553880576581438512352777480488755782570749567264583277260688533231744653271799865425520642785241298149082154398769016459424910029292102938948071191498608832628978454502280595413706931012901579490838000761180050581511451101484203064071556546285278937672623936431408326161568284376607927370849954991280169083109091104876577400435413781343804010391087276864524665563895031700826719328460531468214992302585851709503162215953129737963105286656166155123403929143053017782656112490038452465102586426956167921599450462954397378326866361379500433151120686032622454085294161867355826309810833770122951932102922213360149717486441656586149309245196290233471250453817673074948188811712781558708314951529839224682993423883573541244819786840591916250533215328929226549155250759519186051620914613163539656676605321498103260979884880232173061069031082779950138779990815982671412037501686871715545955474037636231364413743204845502341020809327069446772604517098014576324692870741236031100092703777622984414953541701301474419537412939155111959564882814176928894081078875863433602460675066044217164770179863933922365220462746928542402691610744218372831200527945189120796130779505289377266377456087130088771339648754735682741935687058286812797509608179172050995240370937813557649058052266514812180286448098912143725752743090810751407682432699398438991889787434858909)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [362234426345247027546734564008159652011,69691372300930018442830211557551,587020282844715609114228677569138528021633600862807884863643748889993790027904835244596220196147494636320777056898165743134896,173312599015405833824059582234815739100411192855125655454852531553277351958730118683996111607675163153842108893926512168485890225,71879661469590531770633382541405412548681946550693843660162559950006846005551538983229055098378223314937390609396758849714,8589247504806682855256205491,587020282845947372728041897620502002805037672346925882957363565964432096555302142553151266717803534758353616287586397995509940,173312681677688531381800636574510738484909308671837374954171609899675734194672309840775575363897231486914528352006072860326078645,69691377136633296910143003404470,69691375925493147428529279969463,21156323096139764614014148627135460565277023031062673962764742447957701725470919030403229134773622391538983157945974298618040,173312846951771339624804590990635072727398818765661525026049519618371063123185795591367034674177656268070367870662208092431820985,40242836246230733957379544970733811,315253780724700758069764196442036643365608331628145245335754762389119770763406070408012144348323375819581026222582004,570911791224741243513593725497485558,373681720569846579824986242663024384549323000214226133324692719623497140021846634374732465127390199745438887501181899076217710842,4762839507845081821403706334602193716016683141520106006275643989283147682910753937825457152194265429084269681104057611048664017149,21156323105990717431940766042035045611222320082009311909514562484888905376140587048039979211579267709127577811356606712097024,1785870989814090243561679597899646721173761,32453598578868994207128212440459523,4474496231724798664689642143731419466313871651814630766920610729981199060844985417748869065042808960444067238531407983082182125830,68470284677428910273353301559338799788209521884081249966161701149474537422500761824898246419997077608736628384908133378372,173312598964971265892674648843098567772227367184601338107732812172571306422992647012008861270333003749288650730650933582857611661,729796293700535013267010174806872376679093463067960177438193539372942469518,1419776810721044610192790723322663467190086591976254295174654047755415132661050845515494122671850614626975104462312448591978261752226,173312598964971265892674648843098567772229356659709257461975319099275791256101521116627679057240541143614256897329063167854225918,311059148834382627160449086673809484287]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 43825058137309530735829669891908872948312371889339097530779206315702426190793259828753446240281483361648550556686876017954259844150772824552925376557921197834676871323376315916221264001031123721459527080264862006902113520530478919331306909564427066079415572733744970985914404754911834619095272053807080375445130723445196419609965873471465616805569476852196328449296424267382540788663686903361652862305966536971691162805709429416994959927410367307759761342998354905808746322688323990147216007141130278336749739920708766985589621365658043598797585166602661771003272444324239417680405137396596951395398729290017543033484957642990500409650819402745403659260836561083954912122210670199848760006965272493115365199066108121459363805913038081179494389027866047855687983247140409919177292228721765996598451507113319652097533032610004633137877709386653576534454788525106290797018246339703736720485859043845529958939462853130598808229889649872761977489847649647474897029276065032361085118777007547906008065250163338840231747033683526907544634511721577684417208360621588423695505699217521956536490695759052399087155338019484351435845443644029819612384615652897140699261651952889023683601492302126739643754103692408741829365278194394790839034879160825962508564932179366653057983616401032942144417310430544170499041415856988804804491726213095716619646581239451962104427067988748907378210358602143163465692454330948768137240990749758463954500217917945054812011748071386446084912437545612748072808965081903014704903026453856173206088009993933183141117966946496859593534547179195672975609122030093896498624231929926621891954705307462279105900700004735061736701581689684268170990610263203458670802765225168583324509774378542417660023958901843660748325772384046040357929608392430230751418837552717158747333147014553811643071780473767797793664119317902754484951945853750436931928022306339885850761250223344639654576015876626313844937500254096718181436719327169615421395600263353358489526295871831771662270046234915893155469153184234431550501360900587005408549047042425815294450743278782874001501633647500209333225061107434332629824008920318427901981368430548025735510437044699097054486002052200300379316726473864957564808279436317299492611408444065740081927677151555414610505669620063479635283604971390775875243694891491661284792628042483670167208987488708926627583968230778390129773397868047322987831291882471224949144030838420772966877091632347669419204693645176989055594768427853356491449859364883767245941998110019464904419986736300758632397858192404637928413444422179433810655858151215280638114691272985485004543297954009635139917762864529020722199317280852624112357775384414388769500625218298487107634094056919519616947787613722602121936643813014172945036877259747005118865311039335315868914458214868435524833381623066331909036132681921071997736480528007333338810397867036308907308262279830249236819282349131042692985)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [315253781018275305346241382436525905672583334643789090674058647967897983635123908102175275198839842295771967824964496,265862475865004575340956739614386957201,2308629782974451996710815840283462231927698,69610105912678228122719467299960359417825188193505152349902834097284249229269084803081653521888195963940796735728916736917,39516261793208868784545383011989463757115201609448992932734048911665243520948095083018559309518711457235151388980078618576872892640151,546034812779717039482892151943366099468873297907697272288892057922821280262309235588499677437965894394653725758038694533639064,21726742624325113921106079373575980637189208356843617897604200099761993775275363030235310687948829751115133673027516131722983186380670223075355647]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 18376921937690280469902955314272382184692583636663619213119065217502398383809466486274626644421420447320838660578790631517478940466275972489431450201662849162886936226780160464570707138929573624886981161808625307470286603486870936583598303874935002506351026889661645704890652704043400024539465143794869739155348507096161516304943446489842061297064105560544185415813550367336153679507130322879062774660978887879050586946008949856912583883840863071531859632640130333984335467764460670248819091391867806468955971722583326315817058793608793370404345221819667600057801226250276201437693682157616015295945532387196585978370024558914755417365292999402012552675244783200921578053487303795493478935726522438633540157748578206194794134753888127469813357849809208377896433012397361147658860242409775422947689458324526565488282876753511420526313031488929863366888329884761672025873060727139360217707140495296850043428040126266080053962510435604434198005817849937635053147126708389476112123648919660753647647248320528728953475637806743521156936413995513282718727728971929280168619795182669986300185615062568728598253786903591717738755186566763999222757836950956949382900213915863305790480283626016306265305786897958423140762356987148428773687144259466026234441696025994438048131419429916774009243923232082359932063840690160801983533772342260120135819354397927161048105205574086705351461704707464017849496302673840839261845386617556154796998506818509538776494825236430572386627836282878647273166543410837549209730951902863327741194424690632882987743556279351241554539031268817337953001387040453782484648579776014876997319648462439936827862094220355014086007371910813292019737230645831826805317535859431284625708966860879173136298026225521407083797584144777386957334812943444840200806704890516819707620860792458267413622559984061867189419700512802358495460165587986777791990580652938786460127068554360161101224238746159947122498351373819232766195229304133570843627083821965529174220897258800317334078833169680186789157880217330893400815625040614876729303266152174057076783977133667539346890177912984193113012283673828682385590271787645373796790782541780139978528997861501829759813205366764720750152454919299446802067759667375067327672694429838677001787238108713630582634133036966396924826890941493211536511043877683411540168775481147377552763886473370704656881247809146804628041241150585441085781207023258243321059967884829928104837186923590015273300145830621287645523386720191046036986750860268351649103069097872589992903899384096786020318680376925083567765509894507603708601003693668717091989231995360742382326910825024023919880693857136988135344518961927823060651566846174336719778438130080015877740427626717425954269694514230581272325143647851674180458303851878373490867875618459537366201393510145723038931376425)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [8774372737987125460282395305312991504337822183701235482168336506444217952481082411984540497894605839456477928652647511,271180036964455537027206124799605353561,382976730848738715542343483985531251787246460944297387103723395508761893957535839584908481424583961578441373841992794,395289857785111990296180684016826131101333879466317839187457237197588682011128717900975439629235497716193445088963675,405140359334210610099250444041862034552603814283934200854444310548650112454003020553829006192956726626395102086540380,412528235496034574951552764060638962141056265397146472104684615561946185286158747543469181115747648309046344834722909,419916111657858539803855084079415889729508716510358743354924920575242258118314474533109356038538569991697587582905438,434691863981506469508459724116969744906413618736783285855405530601834403782625928512389705884120413357000073079270495,464243368628802328917669004192077455260223423189632370856366750655018695111248836470950405575284100087605044072000609,40891873368057206742228918752423010,35537247881445889757286355971550307,45037020432807382552209337868029755808060804098796116171333751686964819657284300110980495107298460141313745044031188395732070,4565696008971077954087497593565468882321581893532072303762394581362894742889392262801486911707766866254940792907745802394917776487,4722653366777495269352516043917138963563,368880972378460000182699468181652745326,37970938950183015200887424464596080,69610105912678356558641962743965009623795325110373836957542227521027178534244090470762714477037447884979770902767363796081,184965919950789384916860026699757751362808758379141967674354993529370677344062133782551010040250310804452146535967169943219429243849124457601,21156323096139764614000707970830914444063799357800343619103259076774178538030715151968926853232110797915865564852413819628675,173312598803576951717893799697046851125770644217668785062286363466666302206632215020111942332623305800280607637310066009594506374,575864963371380164006915106746085516724529271837785639288215300469738192300792081283796152269977299204517675353975896571751570,70285929122958786230168477395758022681809915881472175691151483225753871849093804959488631016691982037011912019018659245203,996467079677526580929101913581822694665399,575864963371378961553112726543472837310463715697227622938642419623295787608635988732427215067759697212940340062475529780047033,4717485779938320445526813329148681360516135953031314848749567558161468160149354451103074554717255245153880717742323517978954542268,8358189047537708773602697944255224583521667437656944201738132657361872516269643124901477310577383918000457920505031916,8412366806057751182519581624392922052503652079153834190906561560792710383705451789492171926677850677006567033991703789,4762839507845081821403706348042850020562804354743794102657838220624114450742855058342766506275024568630909320547734646690259512831]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 64243688714200789852658960389297242775630828524861653956392411172483610483792193949804047533231068296757356497826497883066543801863578947744202801915607348448816084635284419944440552328312421929925069077989643475628804030267084849290723144907644821251073923374699203454275693694362014839431613744553416103797889643288213021354455232979654637647345384184989199328205962331232603906502000080182607480565895761282950550219558271417716150867891142606396522966398670974668394331256124778223743059424241130458377927842358461488917380069270690319574074364414966516649024414342154482753853105054636021666131870275068428657795127606674986111952966575853207623627066807651766161672743578393477159391160617155582106827647446560839381977214922757433156160332578599729723526511781915458735683126632512409560196528549247872489803417015680329003978921857346461115143037831992006776867397337530947139636333154290161335996721929757009712086715331364760364695600276466532212574489959375575486034044088012324867566937693947239547333648250383776050419519833719510254074563140766047613639249845435707174085797969904289119985080847473159522548139603376803067906655963340987630041864088408549949983363633627015426748482537767347922088924078300808592924395860381791904744149882214756187550339425850797725635034002580036366365218286241601799825297698568767803959849252479304837242850698525647601213274050745424673551682124839227141532437863612006736592976120830174519363997802784789074553578229074715086210871435816785447633588440472406657916747236029116562253003289272367990981988743177609427968017369772083583206578174476380177663811246986844651246857503961677371810207418387902809106605287306763083448547303593928182788347093272901993123713262833315255045609338740514012416460329624263215105256234972641719120803034589284574639178277028148950404027244884018412645505609390634656851868810200218814712975022988722596048464722819596946317330172628851519291227176409755803769729834678478627534742133597135724365781997873979529475981757865559902800428092452938088485201095147276244992017387126139502340130764972379231428868282546474614567288026841028178012084418446275801170516454831144904388660900059619989148311083844802847722219624868566348239281162935692982810540468302670979605125207230500243006868781348907288164980474601655653726587079169777966729861292094152585466875017898753268149593718431109716420281069624483738236424189291180413160312937958994400878083087158876973912418824935704006562620425621810188318761201300860871800949138032824651009898462289671420886688964892200306565792349899154195200062625968109805414540163764282397186287438032198131404949888114379345291290749252217892566415801754483482050699684173064982437304663427721056945911128181126894462942442898149867820072472925795918225687562248648971893841037178852443973691368154205917667984878176610109769904442287900184313418431265937758573653116628600113048)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [24309097326824901134495244913991593285987773957,3039019297438090766011938626786200721820147821685640557706606026788527843345618434786796783952970283855441318975028385985325244198409,581401307109995339526819620923119350099692766298841064887870556698484781653462109542439468169590912329877545493197027576753674,69610105912678228122719467299960359417825188193505152349902834097284249229269084803081653521888195963940796735728916737547,1419776809398902388472986007118207804422313117430049795169764097896029333915965590158817017215613276099686031608151581152286429261329,173312598803576951717893799697046851125770644217668785063721994116543657243589208878328607647954032367707716745746347063976766994,173312598803576951717893799697046851125770644217668785062396845331402307651986158139015128323161711507969379765218131067659202067,1419776809398902388472986007118207804422313117430960450857575801784481505269758951362964293786686725945276573824009684549716540501524,2582558971696748610107508297220570610847631755732527008405327326705686634821450921246281692451823858074336952594576027157,21156323096139764614000707970830914444063799342977146393192745253758496165497433216028125276431000193421253874087471679122967,581483939106097277098006386864364070563070711642982029652134815229570641526300727723310260558714879125722200656188595117338136,71666098902819966766266730267308613979727778195169807734509420249318385170506147256767630098093698029514143506738297548314,4565710717466383537118824273679978986114826072129265754379138989784645015021642299039176327145029559877134149155268293836253802011,546263715115890594026264105977795173459382674406731170789422326046033031888891039171782393610554473697268464617615907837029916,546098430949865859322552770463918449425895305035163594006292469857688207467272414328754263263840222374979758721616120960364061,3022383279190491773892189354515659103916086158903463420358137008150690373112811138110881964820361680338646873320953118431059967585822,45037020432807382552209337868063195798605604362553829870884222110637268244538179633232243580101489405277242766740620023279135,564709643898041562403283764590279424417460112320403821826296728783246838733037652901684721080383046167960618055780079927143968,568345451726387929697521539896233545930109348251801828925153772149689403075824280765587326105149156847069354859443810270817825,375035563193929008955639747293729710724946187281959558020275428276837763398921564009304972987646243956800495744416623613605686819,3072291333684666441364600809830234610577942026260228118711205640601753556653312399325601504130236192744399915118258382723981502426660,368943271385566697958816815679925043933051099656641022208504060088482450172498198640414624740607931305712716348670890148834160166,379097091066184916438718234811308407104815395586972381736716265583897323125887940912289531012961958080971717365375248932387532328,368943271415849605502684566791111635406036967329551084287636740795479444146537271183000451723229003600231519045536757081509572138,366235586167684747241377521689409405226899821748129388413446819330035478025633339910500476717267929793495785441082261405895339564,68034393828069802145376414234318320764530813269257667878310875325334017106608752887532608256856186982135948651143473770029,568345451726387929697534978364686612755372692905485239590822502023878014506227923406849580425632109764633292369740534539988526,366235586137393219606391850713197462642750464142339046429158183514144873505983787373680054218272754084909361529939512667859430959,173312598803576951717893799697046851125770644217668771492459167203039671288473099017240652938277121017144856365453810616896695856,581483939107329040711819606915727545346474783127100027745854632304008948053698035031865307080370919247755039886876827369713201,45698076401597631151161253176062526847889208781760397390618400482239225448520611456805684317738175426161336256056211754036786,173312598803576951717893799697046851125770644339100414927693898371746022178150349373728199623480664052967914593028613297395576371,173312598803576951717893799697046851125770644339100410404565412539082138444908747471856799105121888051383381801716737988288949812,557336846417325054246122534498451776400639676917736990266960379382216765555480599264649607638628154167620908338861696213954101,45037020432807382552209337868029763956204709436740461245116505324477463863157874774725497651860257558838944097378013129322038,173312598803576951717893799697046851125770644217668771492459167222788136555039447261575064919317397705672112697165490464575565367,21156323096139764614000707970830914444063799357800341631346368268484164169490990987572803606089284187229308546513803115867704,21156323096139764614000707970830914444063799342960861253287825291021874804827482452153864300376802640981892007320134564818489,38268560430854421411046046537534379938915090995437835478238300788722628812450506361892935558575717599893361325324724120288862801079866,4565178484729047168328292042177931346824272338644632822850600470782917552983427744634245843938854707908819842720947255928766443067,173312598803576951717893799697046851125770644217535375386934067021502226149648973662918630902197118845584676029165878895116922430,1419776809398902388472986007118207804422313119420556938511136174617981793616068941992313208066409196578425065822092162218130713718335,557335938595102289317321483589367869085809729043626759037204562875774881652845510159348948044648073896446630190002399038516801,22578847650242844838483889977997761182244270843047040691520664241605421815153770348788569642743294157713589848273437982480036119770672706,4912437461100192498391180553798,4671455130719535094815468764756314795772179402719336070895118608632651415928137371113456054043321376054546122308915635472891489863,4671455130719535094815468764756315463300722692918034235866265539161229867133484503690704831894871829543788102193288955080980147784,1419776809398902388472986007118207804422313117431142576066224945789825758865879676065030038282926925501721975202463138779189710270026,313496047049560163957864960445750484211405297868554771577505082844672072217406256357647440625078363650067916311688604899020318668635614797,4671455130719544946519581760414317749676681143830192248174184676388094137274260578337205929125956194236867286736072718768664587858,4565855406041088382893618846010694423342031750942115375200297049586230057749833002115251949208774110761081363479776855157454777941,36659106903974602188615560240800529298741405643012829002477182130695003159112201903272758967354897789674765911020750725314795993673308,1676260544810931056515026775153643837512777406735625825,1419777488303624465087227100945087417791108239445652164285229998839446889654782970066271659672100382612017518498888624867698419019368,2559600364612691119395756703974990868526990108686184251023561801278202855440413576631183646368951060442780980178839956107059819939882525109939,173312598803576951717893804181458183706689983670566276652595844570994560288432310212349542599534042585241179173165656408888291003,564773715979301764707344903370753340328805239454909858606414148894772740083760957505698466275816743441553046720631605897047772,173312598803576951717893799697046851125770644339100398644210493491058742697282670339398292942910634960154144174540661409450143641,546034812779717039482892157412127138513510638180634580164592806790727363661396751463046343532311325829348161001094464028127133,1369237236387065758,1419776809398902388472986007118207804422313117431142576066225497781234046574824720049091595637730803082341107265171561056810112757670,546034812779717039482892154951102917759295755654160650263884034963776311492931794740795264737050735496955518466782842136408046,757360023949718593403114976399670111010126042632400889,33103031856012343595320166729428986,1411864501709991879945054983089813506114632535226478014680224747937179595224175824952627668490612837463510355206502914478385298835322781325311372171522047]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 290892410093981534076785529700710956083419712799600109722141684349882035360174801437334437786477869958872747790380960554314108495717535205225397503177855024740553209846656740333721656680713719905037179369837107143500226678887014359335403802041296589094065313904143379666587303650122973362137537064383028838514993869814795078016387532053005229735460190162900434358150257573939150417999593383609603731731475334903389634609429128837279451215384120088390672621511048751540492881281527506431526468956928679338342038546229461414806144348706293007608873465058609559887607187255777026825206819616594348166059471815456828835266616271657988293332951162660433221624255189406251596405405603756328454990308949221318335715405341703095334977533181917242966784576457748773882029587671040006514129057921066591192504268999792504294538003180514963204754067814977920587410644728286735375758781080319166041081643026556447785380713925450668616548119353574873102637890070986986829084954709165982447614225161055235641518516395734616754851374397068450428160853508499586453409958569248223741435848171040689302698292400349598914062402691842711028565945694391741275307331427725375575497598994985918202669740294799724180391737647227925570421639584907910000703881972193331953905716721225393283912676481574968895167310179373775952301080152537569926607917948732213677473321965181587017271443100825938453313261154532046477586539942820714508722035216988709135754472059978541542875747479501914962131913625445554068008930674346784359645437447640457525938296946410958888633795761625960026983237397627523908273446673842635320402554833093380309214946413217541271738046700361770068299883198253601213840004702152339703606598204865823216010504303022075883847420566366386842527702758243362427597311112921145612488034891849244798928225369644170561775506360020135973624038798841640559656866505115716787682717730666737851399750783203359888292305343469990843593130860818784558194202157355447931326798781839712083713719874470047827315083716321995489169238442317137419780120412399131117619107950683451870735961612576432625236610868897538766690876984708846631885664283034468830584862103004515715702364245623552978471933089244040491855630176115158035620991888876111610693896658895688217480873141859460865948851794656348703906656161887769546800224606270600489786353964908523397438350699108341505880762812661698629235655340853508985987228359516211740993845183322351023948428483705281664983587640618982469222272612115670004331184622282519471792042210812622460126157736642802728041009199574757320665767969486641839078739286636014235115870291913071503325514445274101657507174722260688503939466841469189355539584286896613587010017077970104293951149719783926163342033922076217456036231221742112018467026319242092418235939771580771965958330901856519539118330099196037927523178915549857526614721666536663206080971717389143811873382012553779035099058013147773582780625617569510114080498807536518956603410682237303709482303881322323528146211699541785572083209371256704959732395081436198293641742582786361471396133335967650189234456449737211903363973762912049131872216271975953573040746208661867401386141483864203996)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [84776730019711454914702050021462900280271222091881,10348721924240466487393379394338322920508764268,709462595451127712726360640990692512946104302140928110,1689066588375012562248876107677297294742247049213022387585439417402406158340524316269953482419618446572885568662965611156706186932733021085872243,265862232723678545942227750459126427765,21156323096139764614000707970830914444063799342977144957575562187910115769608682896023057179206310055104519771859402461655167,2967419107278430314271948193896984103465170,1419776809398902388472986007118207804422313117431142583480537932452241999526467936102176096209248165251618699664421643334523459580128,19308073390912613831011932842501740778473237297975486964625429863763393834157982720147598181171659954314479047729116161984492589759443186,13611604209933888862957925319054376125948241139853495811505181954871438655250801399679916303912203211405989460343217444412743453253527914480501109058,8416060744138663164945732784402310516297878304710440326531681713299358420121529652986992014139246137847892655365796245,70981926160412026746896669804091609682032981312814361948733515304189397583440537355409713570967521107930094462877885903258,315253780724700758069764196444523259547657264838922156576488866589622051517392808995214464232789173304643693100249506,553471692428607336221101199158768221798670062785056296194994661785863628669293464132929331965740263815728578693891439066198435,557272764249151265665074712453596619457613729798925647094696357790372311637686933375190081270455047985771643359231762887717284,2582558971696748610112703284763644045411898166590252385495420085691569418685730516838062256264086905825183403876095734181,2582558971696748612353815058644437638422073261050645176970412519024060405601192380902429603940699352810320929977968734630,67562462454663981472302392475431497391464115627460694738327499809605877794976526461673700590520339019476739979136313962919,68258459492117093553108089439760427720393390970967664659351892904806135673395122632946849121616685802840713821878042603944,2582558971696748625792283511711262901766726944461310845700286707635490809243833643156750086893616916747831226702237905321,151845332962077692816557920569083772549320929296229119884977118391784672187716556128800089727749144469278320281041507387290570962635312968107,11630811636812478253138840298932637405325936808958292123931216411099334710707312762118402606968832195572891595784931712113059057383879084,8083606316856584746592128383557348774817518004615888120270867987701035142674521938453184142613654662128586731697582509,2582558971696748610107508330668702338241973211845348922457942367379956691789840789665525088641577082836425940632325960113,2582558971696748610107508297224645678782410292979281863912197248146066929828447376257892412953750834279574659500041417155,21156323096139764614000707970864297400586051495712215515469915955473874403847134083228138061157478906659547749168075973439952,2582558971696748610107508297224645678782476989222682558040761225033431934063370859769059821918637561847963217462714020312,21156323112147431261939229440162571175105264146425693712219705433076541545766759554952282080314568416565894785602769752535513,70971839246825602969582473257216717541466402136088997178693490207813779028681039826849127432352840091790448137275663561179,4762839507845108910734235197244920292284932116191434054108562124827906791093373049390183104946607497337326911753969138174838026724,13836833545556695645000817020457449033752294736256138097400000332823437769370165793807201472778865791989446461443978613885773244997072033786129134054,1295742871292817803570024467013042035800842462768979416291394514941907616455746603953637472781745020300538913772522341041320347111219001999602157,173312599015405833824059582234816206355734386602825045099029256080529951704822948617559624231584272716101893450759386214474822139,1379747978061769354906204458029853500108348525100360029859210373545301035069523236819158561697854227126726602442735846129302869458619576080897338157150719]
def s17 := Replay.carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 3689457811417481434737082082005560766887926933897435950058736482082090521016942674162266150388904160729533952672193570298404923728568827362819049224128679989251745341152471205792158650214900470579629354631015874962038151588830792513211464580512527697416068274662495195683755742564627324483079299710756348723703512871013471205463122983341193038045849718691944870010482075678218706647710365997797051119002916192072561145642428656395020823860574747558958339471316947809389648314765772816986330502169448134220452255146387714620606739018044646386902552573873814503291687713890740220284820372355438477217108716539232941865737798060930468613434712321212893765881906778828455523597691815089804739309366372732676008155115127798221963638542646181097331774602202016165091758194085644550770706341338881307827332695075587678132578920868010565223298662123399346456188148124400048611826430052079586983209757808651558647363578918604028653052384504631490537857377262561695307122137841141272814325484995172076412803174433748215698742054433387533007462599579184308595404312327283431520470410965669377212209189279072468693687118257274245423366343596086769173741080609340993048233980078355562492222196756191917400524441660496861238754872687716196533310530056970692835327857164062838331136067955895221333292809237465836585209732509089861717438529291987710743964515056008833202093934166506674420943529594882286068693825403857284118944449483861832379605637308636599631868977282223630959324784100021794328144739610542825040546630755043100170056347626641096037231593135659542722738577068026481781219952323590012047055981472635896621337625293670193216689180079554653894866529743384976189479391357258006074196293347019583716488188713075760672516965597426962152259364833438566805622364912600135369891293766836402931129140675215167881588779575843072155260728918789585003223816744847485447144795051368830717918212959449650880905854235343945938080185664323295971724220290689801078939451848281649166417863216340368135773991221866147439289075716238859759658363309911415009953351166017368960357489731123529646587963366286386690977613851311085731733139757763779282710509148826094629628418474331195261196773403692656979106316270369881993474773952344726079321066208312942763164969035610220748408353899401713886836448225227739915298347062462960876122778249800559503591885430269845118662731619479865615094297046464347400172380869424376050934327846374757486434834838826768591537823622174009898707237660032128387455576804518587470165516503049632788439909184066281279279410222017000880457559952131929671647294865073305701764112454998649275113943353081493942360504610453403466691710555350902470074739122930588966475806085783047589600764007897766270635937788020869593096604470411788597256444661988560834437781925013457790624728646083261248828144515641075984282184369196094338917305203651147147156171494773997813674358921739226452486910999529347410708899134869247954195061400520873553815462178504270060913112263488010310051519489046070446125058929092)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [38483127529870698006563012260505119127744909461327299600918986248785490797323955226081259921187694351958061200289]
def s18 := Replay.carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 418 s17 12800 (Replay.Compact.unpack 418 12800 2050519888301898788284350977974982818943534821195502020299264309741368345539040645790895165949871736847201690202705698020817213734703925995698044958619258266083574796379859222072581798384197592861360725864532871431185397963956657053968338633592852145170591778946462061514858626597014767464746685268199841009669108595500055233766441707197031683968891699463999770547719192075119483139053057383424095878507671246612129884260399219608107522035622162360666544502680703496672673978237913057065172032398544291321259266444180909536126460163500726131301456435791088082860921247947558250670640196859796358001011336975228563787829746741353808118816642824683057796103596786564981919368488604518228642504682513697190959699351625644114450271243792928599250285104532817456170698929473368378080685226792426522818638185616238096444437084048127290362284065806839381998335700113290600289022443749228897448606085773308821680411487562195918589100733201721113250724763030835958096245966588932476301667412825498074225987921672338862855136877323385674523802791230418302458505912325287736737688870654916972914315184071453418235095015459253882067970461085083228297407511339730759254755385788656882282734062787475653491834463154072747042616457382325488726639052751581214098739662324112661840823670031098388908435782326060566757695619870128245946143249170569444308654144538407667948993345525368320411978249626355703926954422332669512533915934889232306025826796740672947543566503514263502371075061481177715458342529129855022176782456991390170497398034061944729872461211988350068591480262209556094065658024945618089425765892200035852262401336056846522232036691509595806643379612647161497300851136271981911474797582848972172409623239912661929358528757922360609802072649490540451541482738771415004713866563424355203609865241811138281823036704723585523764333360137021319360749295763916303789974837386202499947222091807476327452772460208856429040833419217007776417525445745361691403362539444105027406332062139483846129868114941300686818062202862196643314597470631636079276881597505568164691816917325554291157499329442243259059456273684476641787762235252540658636333712583850733029210041913614564593745137448406451739449129409353484771663680205581129525470628344074665139975821960809889456741418181358814334883046956687950506593805801862261638656)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 119410592268621897956933829693661592802903138817291949448118116411205838963304 := by
  have h := step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))) 13217
  rw [show get s18 13217 = 119410592268621897956933829693661592802903138817291949448118116411205838963304 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 119410592268621897956933829693661592802903138817291949448118116411205838963304)
    (b1 : f 1 = true)
    (b2 : f 2 = true)
    (b3 : f 3 = false)
    (b4 : f 4 = true)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b15 : f 15 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b24 : f 24 = true)
    (b26 : f 26 = true)
    (b28 : f 28 = false)
    (b29 : f 29 = false)
    (b32 : f 32 = true)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b61 : f 61 = true)
    (b64 : f 64 = false)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b90 : f 90 = true)
    (b102 : f 102 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b128 : f 128 = false)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 119410592268621897956933829693661592802903138817291949448118116411205838963304 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (119410592268621897956933829693661592802903138817291949448118116411205838963304 : Nat).testBit z.val → z.val=3 ∨ z.val=5 ∨ z.val=6 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=31 ∨ z.val=40 ∨ z.val=45 ∨ z.val=49 ∨ z.val=53 ∨ z.val=56 ∨ z.val=58 ∨ z.val=65 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=128 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=181 ∨ z.val=205 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=256 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b3,b4,b12,b13,b15,b20,b22,b24,b26,b28,b29,b32,b49,b51,b61,b64,b65,b76,b77,b86,b90,b102,b112,b113,b125,b128] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have b15 : plus l z d 15 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j9.mpr trivial)
  have b20 : plus l z d 20 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j15.mp (eq.mp a))
  have b22 : plus l z d 22 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 21 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 21 0) (portPin (p:=z) (d:=d) (t:=l) hp 21 0 ins (by decide))
  have b24 : plus l z d 24 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 24 = true ↔ (∃ i,(z i).2.val=23 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 23 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j14.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => j13.mp (eq.mp a))
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j7.mp (eq.mp a))
  have b32 : plus l z d 32 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j12.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => j10.mp (eq.mp a))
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
  have b125 : plus l z d 125 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 60 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 60 1) (portPin (p:=z) (d:=d) (t:=l) hp 60 1 ins (by decide))
  have b128 : plus l z d 128 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 128 = true ↔ (∃ i,(z i).2.val=63 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j11.mp (eq.mp a))
  exact block27 (plus l z d) result b1 b2 b3 b4 b12 b13 b15 b20 b22 b24 b26 b28 b29 b32 b49 b51 b61 b64 b65 b76 b77 b86 b90 b102 b112 b113 b125 b128
